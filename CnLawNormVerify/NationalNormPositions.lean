import Lean
import CnLawNational

/-!
Project the compiled per-law lists, including their shards. The Python driver
supplies only paired statute and items constants from the skeleton index.
-/
open Lean CnLaw CnLawNational

namespace CnLawNormVerify.NationalNormPositions

def positions (law : Statute) (items : List Item) : IO Unit := do
  let mut byId : Std.HashMap String Sec := {}
  let mut sections := #[]
  for sec in law.sections do
    if sec.lawId != law.id || byId.contains sec.id then
      throw <| IO.userError s!"{law.id}: foreign or duplicate section {sec.id}"
    byId := byId.insert sec.id sec
    sections := sections.push <| Json.mkObj [
      ("id", toJson sec.id), ("article", toJson sec.articleNo),
      ("suffix", toJson sec.articleSuffix), ("paragraphs", toJson (sec.subs.map Prod.fst)),
      ("source", toJson sec.sourceFile), ("line", toJson sec.lineNo)]
  let mut locations := #[]
  for item in items do
    let loc := item.loc
    unless byId[loc.sec.id]? == some loc.sec && loc.valid && loc.idx.isSome do
      throw <| IO.userError s!"{law.id}: orphan or mismatched Item {loc.sec.id} paragraph {loc.path}, index {loc.idx}"
    locations := locations.push <| toJson (loc.sec.id, loc.path, item.rules.length)
  IO.println <| Json.compress <| Json.mkObj [
    ("law_id", toJson law.id), ("title_zh", toJson law.titleZh),
    ("mirror_path", toJson law.chinaLawPath), ("sections", Json.arr sections),
    ("items", Json.arr locations)]

def emitHeader : IO Unit := IO.println <| Json.compress <| Json.mkObj [
  ("pinned_mirror_commit", toJson S.Index.pinnedMirrorCommit),
  ("as_of_date", toJson S.Index.asOfDate),
  ("statutes", toJson S.Index.totalStatutes), ("compiled_statutes", toJson N.Index.compiledStatutes),
  ("units", toJson S.Index.totalArticles), ("paragraphs", toJson S.Index.totalParagraphs),
  ("items", toJson N.Index.totalItems), ("norms", toJson N.Index.totalNorms)]

end CnLawNormVerify.NationalNormPositions
