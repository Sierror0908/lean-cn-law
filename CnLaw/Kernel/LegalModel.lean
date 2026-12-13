import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Interpretation

/-! 具体法律模型的解释关联。
不加载全国抽取，也不判断解释的法律权威。 -/
namespace CnLaw

/-- 法律模型通过具体解释关联版本化法源，类型为实际模型判断而非抽取字段。 -/
structure LegalModel (α : Type) where
  reading : CnLaw.Interpretation.Reading LawSource.SourceText
  expected : α

namespace LegalModel
open LawSource

/-- 下游定位从解释的法源派生，不在作者模型中另填一份。 -/
def provision (m : LegalModel α) : Provision := m.reading.source.provision
def quotation (m : LegalModel α) : String := m.reading.source.quotation
def supporting (m : LegalModel α) : List SourceText := m.reading.supporting.map (·.source)
def readingCompleteness (m : LegalModel α) : Option Bool := some (m.reading.described && !m.quotation.trimAscii.isEmpty &&
    m.supporting.all (fun s => !s.quotation.trimAscii.isEmpty))

/-- 明列模型的原文术语与类型化值精确对应。映射关联实际模型声明（包括版别），
正面表内的每个词组非空、互不重复，且它们的值恰好覆盖模型明列集合。
这不声称原文解释已经获得审定；同义词、未列项和开放列举须另有解释。 -/
structure EnumerationMapping (model : LegalModel (List α)) where
  entries : List (String × List α)
  termsPresent : entries.all (fun e => !(e.1 == "") && !e.2.isEmpty) = true
  distinctTerms : (entries.map Prod.fst).Nodup
  distinctValues : (entries.flatMap Prod.snd).Nodup
  complete : (entries.flatMap Prod.snd).Perm model.expected

/-- Canonical words must be readable in this exact source quotation, not
invented from a different edition. Explicit supporting paragraphs of that same
law and edition may supply an item. Alternative expressions remain a separate
interpretive question; this is a structural check only. -/
def EnumerationMapping.sourceTermsPresent {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) : Bool :=
  mapping.entries.all (fun e =>
    !e.1.trimAscii.isEmpty &&
      (model.quotation.contains e.1 || model.supporting.any (fun source =>
        decide (source.provision.law = model.provision.law ∧
          source.provision.edition = model.provision.edition) && source.quotation.contains e.1)))

/-- 仅解码该版本已声明的明列词组；未知词组不猜测。 -/
def EnumerationMapping.decode {α : Type} {model : LegalModel (List α)} (mapping : EnumerationMapping model) (text : String) : Option (List α) :=
  (mapping.entries.find? (fun e => e.1 == text)).map Prod.snd

/-- 对照的法律行为类别；不暴露抽取记录的内部结构。 -/
inductive EnumerationRelation where | authority | procedure | composition
  deriving DecidableEq

/-- 专题作者只声明所解释的主体、前提、原文语句及类型化解码。
正反语句改写为可审查的例子，不直接操作 Norm。 -/
structure EnumerationProjection (model : LegalModel (List α)) where
  relation : EnumerationRelation
  paragraphRelations : List EnumerationRelation
  actor : String
  prerequisites : List String
  decode : String → Option (List α)
  variants : List ((String → String) × Option Bool) := []
  wrongActors : List String := []

/-- 正文版别见证使用已核对的条号标题（包含原文分隔空格）。 -/
structure HistoricalQuotation where
  source : SourceText
  heading : String

end LegalModel
end CnLaw
