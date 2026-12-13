import CnLawNormVerify.Comparison
import CnLaw.Kernel.LegalModel

/-! 经人工核对的抽取记录与语义值之间的有限映射。法源、版本及释义由调用方提供。
完全相同的证据记录有多种映射时返回待定，不选取第一条。 -/
namespace CnLawNormVerify
open CnLaw CnLaw.LawSource CnLaw.LegalModel

structure EvidenceRow (α : Type) where
  record : Norm
  meaning : α

/-- 单条记录的严格适配。包含引句、条件、例外、时间、数量、范围及引用。
用于已核定的表达；更宽的等价关系由各比较方面另行证明。 -/
def decodeReviewed (evidence : List (EvidenceRow α)) (rules : List Norm) : Option α := do
  let [r] := rules | none
  let [entry] := evidence.filter (fun e => e.record == r) | none
  return entry.meaning

/-- 比较明列项，允许顺序不同，同时保留重复次数。词项的切分和已核定的释义由调用方提供。 -/
def compareEnumeration [DecidableEq α] (tokens : List String) (decode : String → Option α)
    (expected : List α) : Option Bool := do
  let actual ← tokens.mapM decode
  return decide (actual.Perm expected)

/-- 通用明列动作投影。词语、切分、类型化解码及期望均由相应来源模型提供；
未审阅的其他结构字段返回待定，不把表面相同当作整个规范一致。
引文及版本由调用方独立检查。 -/
def compareEnumeratedRecord [DecidableEq α] (r : Norm) (kind : NKind) (actor : String)
    (conditions : List String) (decode : String → Option (List α))
    (expected : List α) : Option Bool := do
  guard (r.cond == conditions && r.exc.isEmpty && r.when.isEmpty &&
    r.amt.isEmpty && r.scope.isEmpty && r.refs.isEmpty)
  let actual ← decode r.what
  return r.kind == kind && r.who == actor && decide (actual.Perm expected)

/-- 由审核方提供已辨认的主体范围表达；其他字段须与审核记录完整一致。
未知表达、引句偏差、未读或非唯一记录返回待定。 -/
def compareReviewedScope [DecidableEq α] (binding : LegalModel (List α))
    (template : Norm) (phrases : List (String × List α)) (source : Lookup) : Option Bool := do
  guard (template.quote == binding.quotation)
  let actual ← source.decode (decodeReviewed (phrases.map fun (phrase, meaning) =>
    ⟨{template with who := phrase}, meaning⟩))
  return decide (actual.Perm binding.expected)

def compareReviewedValue [DecidableEq α] (binding : LegalModel α)
    (evidence : List (EvidenceRow α)) (source : Lookup) : Option Bool := do
  let actual ← source.decode (decodeReviewed (evidence.filter (fun e => e.record.quote == binding.quotation)))
  return decide (actual = binding.expected)

/-- 独立抽取回归。语句改写和主体反例由类型化专题描述供给；
额外不受支持的范围、缺失前提和缺失快照统一检查。 -/
def enumerationProjectionRegressions [DecidableEq α] (model : LegalModel (List α))
    (projection : LegalModel.EnumerationProjection model) (snapshot : Snapshot) : List Bool :=
  let relationKind : EnumerationRelation → NKind
    | .authority => .power
    | .procedure => .procedure
    | .composition => .definition
  let kind := relationKind projection.relation
  -- One paragraph may contain several independently sourced numbered
  -- items. A unique exact excerpt can locate its record without requiring a
  -- statute-specific item parser. Whole-paragraph comparisons stay separate.
  let scopedRows := (lookup model.provision snapshot).decode (fun rs =>
    if rs.length == 1 || String.join (rs.map Norm.quote) == model.quotation then some rs
    else
      match rs.filter (·.quote == model.quotation) with
      | [r] => some [r]
      | _ => none)
  let rows := scopedRows.bind (fun rs => do
    guard (decide ((rs.map Norm.kind).Perm (projection.paragraphRelations.map relationKind)))
    let [r] := rs.filter (fun r => r.kind == kind) | none
    return r)
  let compare (edit : Norm → Norm) : Option Bool := do
    let r ← rows
    compareEnumeratedRecord (edit r) kind projection.actor projection.prerequisites
      projection.decode model.expected
  -- Exact quotation evidence is an independent first result, distinct from
  -- the typed structured comparison and its mutations.
  let quoteMatches := scopedRows.map (fun rs => String.join (rs.map Norm.quote)) == some model.quotation
  [quoteMatches, compare id == some true,
    compare (fun r => {r with scope := "synthetic-unsupported-scope"}) == none,
    (lookup model.provision {snapshot with items := []}).decode some == none] ++
  (if projection.prerequisites.isEmpty then [] else
    [compare (fun r => {r with cond := []}) == none]) ++
  (projection.variants.map fun (edit, expected) =>
    let changed := rows.any (fun r => edit r.what != r.what)
    changed && compare (fun r => {r with what := edit r.what}) == expected) ++
  (projection.wrongActors.map fun actor => compare (fun r => {r with who := actor}) == some false)

/-- Exact quote of a uniquely located compiled item, independent of projection. -/
def quotationRegressions (source : SourceText) (snapshot : Snapshot) : List Bool :=
  [((lookup source.provision snapshot).decode (fun rs => some (String.join (rs.map Norm.quote)))) ==
    some source.quotation]

/-- Historical raw-text witness: exact paragraph under explicit article heading.
This is deliberately not a historical Norm comparison. -/
def historicalQuotationRegressions (witness : HistoricalQuotation) (text : String) : List Bool :=
  let allLines := text.splitOn "\n"
  let lines := allLines.dropWhile (!·.startsWith witness.heading)
  let result : Option String := do
    guard ((allLines.filter (·.startsWith witness.heading)).length == 1)
    let paragraph ← witness.source.provision.paragraph.toNat?
    if paragraph == 0 then none
    else if paragraph == 1 then lines.head?.map (fun s => (s.drop witness.heading.length).toString)
    else lines[paragraph - 1]?
  [result == some witness.source.quotation]

def unavailableExtractionRegressions (source : SourceText) (snapshot : Snapshot) : List Bool :=
  [(lookup source.provision snapshot).decode some == none]

end CnLawNormVerify
