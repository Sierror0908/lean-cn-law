import CnLawNational
import Lean.Data.Json

/-! Read compiled rules. national_tension_evidence.py appends the calls for the
    statute modules in the pinned skeleton index, then runs Lean on stdin. -/

open CnLaw Lean

namespace CnLawNormVerify.NationalTensionEvidence

private def locationJson (loc : Loc) : Json :=
  let s := loc.sec
  Json.mkObj [
    ("law_id", toJson s.lawId), ("section_id", toJson s.id),
    ("article", toJson (toString s.articleNo ++
      if s.articleSuffix == 0 then "" else "_" ++ toString s.articleSuffix)),
    ("path", toJson loc.path), ("idx", toJson loc.idx),
    ("source_file", toJson s.sourceFile), ("line_no", toJson s.lineNo)]

private def ruleJson (n : Norm) : Json :=
  Json.mkObj [
    ("kind", toJson ((reprStr n.kind).splitOn ".").getLast!),
    ("who", toJson n.who), ("what", toJson n.what),
    ("cond", toJson n.cond), ("exc", toJson n.exc),
    ("when", toJson n.when), ("amt", toJson n.amt), ("scope", toJson n.scope),
    ("refs", toJson (n.refs.map locationJson)), ("quote", toJson n.quote)]

def dumpRules (law : Statute) (digest : String) (items : List Item) : IO Unit := do
  IO.println (Json.mkObj [
    ("law_id", toJson law.id), ("title_zh", toJson law.titleZh),
    ("sha256", toJson digest), ("effective_date", toJson law.effectiveDate)]).compress
  for item in items do
    let loc := item.loc
    unless loc.valid && loc.idx.isSome && loc.sec.lawId == law.id &&
        !loc.sec.sourceFile.isEmpty && loc.sec.lineNo > 0 do
      throw (IO.userError s!"invalid location: {loc.sec.id}/{loc.path}")
    IO.println (Json.mkObj [
      ("location", locationJson loc), ("rules", toJson (item.rules.map ruleJson))]).compress

def emitHeader : IO Unit := IO.println (Json.mkObj [
  ("pinned_mirror_commit", toJson CnLawNational.S.Index.pinnedMirrorCommit),
  ("as_of_date", toJson CnLawNational.S.Index.asOfDate)]).compress

end CnLawNormVerify.NationalTensionEvidence
