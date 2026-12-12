import CnLaw.Kernel.TextPosition
import CnLaw.Generated.EditionHistory
import CnLaw.Generated.CorpusDigests
import CnLaw.Generated.SkeletonProofs
import CnLaw.Generated.DatedReferenceData

namespace CnLaw.CorpusPosition

/-- All current and archived statutes verified in this checkout. -/
def allCheckedStatutes : List Statute :=
  Generated.allStatutes ++ Generated.EditionHistory.archivedStatutes

/-- Pin a location in this checkout. Look up the section in the generated
corpus before validating its paragraph, including for supplied or stale Locs. -/
def pin (l : Loc) : Option TextPosition := do
  let statute ← Generated.allStatutes.find? (fun s => s.id == l.sec.lawId)
  let sec ← statute.sections.find? (fun s => s.articleId == l.sec.articleId)
  TextPosition.ofLoc? Generated.corpusDigest? { l with sec := sec }

/-- Pin an article, paragraph, item, subitem or deeper node in a current or archived source. -/
def pinPath (corpusId : String) (article : ArticleId) (path : StructuralPath) : Option TextPosition := do
  let statute ← allCheckedStatutes.find? (fun s => s.id == corpusId)
  let sec ← statute.sections.find? (fun s => s.articleId == article)
  TextPosition.ofPath? Generated.corpusDigest? sec path

/-- Resolve a dated edition first, then check the actual article and path in that source. -/
def pinAt (instrument : String) (day : Edition.Day) (article : ArticleId) (path : StructuralPath) :
    Option TextPosition := do
  let .unique v := Edition.lookup Generated.EditionHistory.versions instrument day | none
  pinPath v.corpusId article path

/-- Every returned position comes from the unique recorded edition and an existing
path in that edition. This selects text, not a case-specific applicable rule. -/
theorem pinAt_some_iff (instrument : String) (day : Edition.Day) (article : ArticleId)
    (path : List Nat) (position : TextPosition) :
    pinAt instrument day article path = some position ↔
      ∃ version, Edition.lookup Generated.EditionHistory.versions instrument day =
        .unique version ∧ pinPath version.corpusId article path = some position := by
  cases h : Edition.lookup Generated.EditionHistory.versions instrument day <;>
    simp [pinAt, h]

/-- Unknown instruments, dates outside recorded periods, conflicting editions,
and absent structural paths cannot produce a pinned position. -/
theorem pinAt_none_iff (instrument : String) (day : Edition.Day) (article : ArticleId)
    (path : List Nat) :
    pinAt instrument day article path = none ↔
      ∀ version, Edition.lookup Generated.EditionHistory.versions instrument day =
        .unique version → pinPath version.corpusId article path = none := by
  cases h : Edition.lookup Generated.EditionHistory.versions instrument day <;>
    simp [pinAt, h]

/-- Every current corpus has an edition record, including texts whose legislative
events have not been ingested. Historical intervals remain separately recorded. -/
theorem current_editions_registered (statute : Statute) (h : statute ∈ Generated.allStatutes) :
    ∃ version ∈ Generated.EditionHistory.versions,
      version.instrument = statute.id ∧ version.corpusId = statute.id := by
  have covered : Generated.allStatutes.all (fun s =>
      Generated.EditionHistory.versions.any (fun v =>
        v.instrument == s.id && v.corpusId == s.id)) = true := by decide +kernel
  have present := (List.all_eq_true.mp covered) statute h
  simpa only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] using present

/-- Query text validity for any pinned position (article, paragraph, item, subitem or deeper)
on a calendar day, with an independently verified boundary-exception layer. -/
def resolveAtWith (verify : DatedReference.BoundaryException → Bool)
    (exceptions : List DatedReference.BoundaryException)
    (p : TextPosition) (d : DatedReference.Day) : DatedReference.ValidityAnswer :=
  p.resolveValidityWith Generated.corpusDigest? allCheckedStatutes verify exceptions
    DatedReference.Generated.provisionWindows d

/-- Query text validity for any pinned position (article, paragraph, item, subitem or deeper)
on a calendar day. Verifies the snapshot digest and structural existence first, then applies
explicit inheritance from enclosing scopes and local partial-repeal/commencement overrides
within ancestor bounds. Text validity is kept separate from case-specific intertemporal applicability. -/
def resolveAt (p : TextPosition) (d : DatedReference.Day) : DatedReference.ValidityAnswer :=
  p.resolveValidity Generated.corpusDigest? allCheckedStatutes
    DatedReference.Generated.provisionWindows d

/-- Legacy article/paragraph-only window lookup adapter, retained for migration compatibility. -/
def resolveLegacyAt (p : TextPosition) (d : DatedReference.Day) : DatedReference.Answer :=
  match p.datedTarget? Generated.corpusDigest? with
  | some target => DatedReference.resolve DatedReference.Generated.windows target d
  | none => .unknownTarget

/-- Every determined answer from `resolveAt` is backed by digest verification, structural
existence in `allCheckedStatutes`, a matching window in `provisionWindows`, matching
interval status, and accurate direct-vs-inherited provenance. -/
theorem resolveAt_determined_sound
    {p : TextPosition} {d : DatedReference.Day}
    {st : DatedReference.ValidityStatus} {basis : DatedReference.ValidityBasis}
    (h : resolveAt p d = .determined st basis) :
    Generated.corpusDigest? p.corpusId = some p.sha256 ∧
    (∃ statute ∈ allCheckedStatutes, statute.id = p.corpusId ∧
      ∃ sec ∈ statute.sections, sec.articleId = p.article ∧ sec.hasPath p.path = true) ∧
    basis.window ∈ DatedReference.Generated.provisionWindows ∧
    basis.window.scope.covers p.corpusId p.article p.path = true ∧
    basis.window.statusAt d = st ∧
    basis.isDirect = basis.window.scope.isExact p.corpusId p.article p.path :=
  TextPosition.resolveValidity_determined_sound h

private theorem generatedWindow_unique {a b : DatedReference.ProvisionWindow}
    (ha : a ∈ DatedReference.Generated.provisionWindows)
    (hb : b ∈ DatedReference.Generated.provisionWindows) (hs : a.scope = b.scope) : a = b := by
  have checked : DatedReference.Generated.provisionWindows.all (fun a =>
      DatedReference.Generated.provisionWindows.all (fun b => a.scope != b.scope || a == b)) = true :=
    by decide +kernel
  have hab := (List.all_eq_true.mp ((List.all_eq_true.mp checked) a ha)) b hb
  simpa [hs] using hab

/-- Cross-window invariant for `resolveAtWith` on this checkout's registered windows:
whenever a query determines `inForce`,
every covering ancestor window that is not itself `inForce` on day `d` must have a
verified `BoundaryException` authorizing that position and day. -/
theorem resolveAtWith_inForce_ancestors_authorized
    {verify : DatedReference.BoundaryException → Bool}
    {exceptions : List DatedReference.BoundaryException}
    {p : TextPosition} {d : DatedReference.Day} {basis : DatedReference.ValidityBasis}
    (h : resolveAtWith verify exceptions p d = .determined .inForce basis) :
    ∀ anc ∈ DatedReference.Generated.provisionWindows,
      anc.scope.covers p.corpusId p.article p.path = true →
      anc.statusAt d ≠ .inForce →
      ∃ ex ∈ exceptions, ex.authorizes verify anc p.corpusId p.article p.path d = true := by
  intro anc ha hcov hne
  obtain ⟨a, hb, hs, hst⟩ := TextPosition.resolveValidityWith_inForce_ancestors_authorized h anc ha hcov
  rw [generatedWindow_unique hb ha hs] at hst
  exact hst.resolve_left hne

/-- Cross-window containment invariant for default `resolveAt`: without verified boundary
exceptions, `resolveAt` returns `inForce` only if every covering ancestor window is also `inForce`. -/
theorem resolveAt_inForce_all_ancestors_inForce
    {p : TextPosition} {d : DatedReference.Day} {basis : DatedReference.ValidityBasis}
    (h : resolveAt p d = .determined .inForce basis) :
    ∀ anc ∈ DatedReference.Generated.provisionWindows,
      anc.scope.covers p.corpusId p.article p.path = true →
      anc.statusAt d = .inForce := by
  intro anc ha hcov
  obtain ⟨a, hb, hs, hst⟩ := TextPosition.resolveValidity_inForce_all_ancestors_inForce h anc ha hcov
  simpa only [generatedWindow_unique hb ha hs] using hst

/-- Article 17-1 is an article in its own right; Article 17 paragraph 1 has a
different article identifier and a one-step paragraph path. -/
theorem criminal_inserted_article_and_paragraph :
    (pin ⟨Generated.CriminalLawGeneral.sec_17_1, "", none⟩).map
        (fun p => (p.article, p.path)) = some (⟨17, 1⟩, []) ∧
    (pin ⟨Generated.CriminalLawGeneral.sec_17, "1", some 0⟩).map
        (fun p => (p.article, p.path)) = some (⟨17, 0⟩, [1]) := by decide

/-- Article 32(1) of Labor Disputes Interpretation I is partially repealed starting
1 September 2025 (direct provision override), while Article 32(2) and the article
root continue in force by explicit inheritance from the instrument window. -/
theorem labor_partial_repeal :
    let query := fun path index day =>
      (pin ⟨Generated.LaborDisputeInterp1.sec_32, path, some index⟩).map
        (fun p => resolveAt p day)
    let rootQuery := fun day =>
      (pin ⟨Generated.LaborDisputeInterp1.sec_32, "", none⟩).map
        (fun p => resolveAt p day)
    let first : DatedReference.ProvisionWindow :=
      ⟨.provision "labor_dispute_interp1" ⟨32, 0⟩ [1], 20210101, some (20250901, .repealed)⟩
    let corpus : DatedReference.ProvisionWindow :=
      ⟨.corpus "labor_dispute_interp1", 20210101, none⟩
    query "1" 0 20201231 = some (.determined .notYetInForce (.direct first)) ∧
    query "1" 0 20250831 = some (.determined .inForce (.direct first)) ∧
    query "1" 0 20250901 = some (.determined .repealed (.direct first)) ∧
    query "2" 1 20250901 = some (.determined .inForce (.inherited corpus)) ∧
    rootQuery 20250901 = some (.determined .inForce (.inherited corpus)) := by decide

/-- The four printed subitems of Income Tax Implementation Regulations Art. 6(1)(5)
include subitem four. A fifth subitem and a nonexistent item are absent. -/
theorem income_tax_subitem_path :
    (pinPath "income_tax_impl" ⟨6, 0⟩ [1, 5, 4]).map TextPosition.path = some [1, 5, 4] ∧
    pinPath "income_tax_impl" ⟨6, 0⟩ [1, 5, 5] = none ∧
    pinPath "income_tax_impl" ⟨6, 0⟩ [1, 10] = none := by decide

/-- Deep structural path `[1, 5, 4]` in Income Tax Implementation Regulations Art. 6
resolves cleanly via explicit corpus-level inheritance rather than returning unknownTarget
or silently fabricating subitem-level evidence; nonexistent paths and mismatched digests
are explicitly rejected. -/
theorem income_tax_subitem_validity :
    let corpusWin : DatedReference.ProvisionWindow :=
      ⟨.corpus "income_tax_impl", 20190101, none⟩
    let forgedMissing : TextPosition :=
      ⟨"income_tax_impl",
        "a446e421817436caf81febc10edf2b320f9a74a7c30779f57624f47803003b43",
        ⟨6, 0⟩, [1, 5, 5]⟩
    let forgedDigest : TextPosition :=
      ⟨"income_tax_impl", "0000", ⟨6, 0⟩, [1, 5, 4]⟩
    (pinPath "income_tax_impl" ⟨6, 0⟩ [1, 5, 4]).map (fun p => resolveAt p 20181231) =
      some (.determined .notYetInForce (.inherited corpusWin)) ∧
    (pinPath "income_tax_impl" ⟨6, 0⟩ [1, 5, 4]).map (fun p => resolveAt p 20190101) =
      some (.determined .inForce (.inherited corpusWin)) ∧
    (pinPath "income_tax_impl" ⟨6, 0⟩ [1, 5, 4]).map (fun p => resolveAt p 20261210) =
      some (.determined .inForce (.inherited corpusWin)) ∧
    resolveAt forgedMissing 20261210 = .unknown .nonexistentPosition ∧
    resolveAt forgedDigest 20261210 = .unknown .unverifiedDigest := by decide

/-- Article 57 in the law of 2007 applies as a text version until 30 June 2013.
Its successor contains four new items. Contract-specific transitions are separate. -/
theorem labor_amendment_cutover :
    (pinAt "labor_contract_law" 20121228 ⟨57, 0⟩ []).map TextPosition.corpusId =
      some "labor_contract_law_2007" ∧
    (pinAt "labor_contract_law" 20130630 ⟨57, 0⟩ []).map TextPosition.corpusId =
      some "labor_contract_law_2007" ∧
    pinAt "labor_contract_law" 20130630 ⟨57, 0⟩ [1, 1] = none ∧
    (pinAt "labor_contract_law" 20130701 ⟨57, 0⟩ [1, 4]).map TextPosition.corpusId =
      some "labor_contract_law" := by decide

/-- Historical edition validity distinguishes notYetInForce, inForce, and superseded
across the 2007 -> 2012 Labor Contract Law cutover, including deep item paths. -/
theorem labor_2007_superseded_validity :
    let w2007 : DatedReference.ProvisionWindow :=
      ⟨.corpus "labor_contract_law_2007", 20080101, some (20130701, .superseded)⟩
    let w2012 : DatedReference.ProvisionWindow :=
      ⟨.corpus "labor_contract_law", 20130701, none⟩
    (pinPath "labor_contract_law_2007" ⟨57, 0⟩ []).map (fun p => resolveAt p 20071231) =
      some (.determined .notYetInForce (.inherited w2007)) ∧
    (pinPath "labor_contract_law_2007" ⟨57, 0⟩ []).map (fun p => resolveAt p 20130630) =
      some (.determined .inForce (.inherited w2007)) ∧
    (pinPath "labor_contract_law_2007" ⟨57, 0⟩ []).map (fun p => resolveAt p 20130701) =
      some (.determined .superseded (.inherited w2007)) ∧
    (pinPath "labor_contract_law" ⟨57, 0⟩ [1, 4]).map (fun p => resolveAt p 20130630) =
      some (.determined .notYetInForce (.inherited w2012)) ∧
    (pinPath "labor_contract_law" ⟨57, 0⟩ [1, 4]).map (fun p => resolveAt p 20130701) =
      some (.determined .inForce (.inherited w2012)) := by decide

/-- Arbitrary-depth child nodes can serve as verified citation targets via `PinnedRef`. -/
theorem pinned_deep_citation_example :
    (do
      let site ← pinPath "income_tax_law" ⟨2, 0⟩ [1]
      let target ← pinPath "income_tax_impl" ⟨6, 0⟩ [1, 5, 4]
      let ref : PinnedRef := ⟨site, target, "个人所得税法实施条例第六条第一款第五项第四目"⟩
      pure (ref.validIn Generated.corpusDigest? allCheckedStatutes)) = some true := by decide

/-- Provision-level resolution distinguishes expired rules, partial delayed commencement,
deep child inheritance of a paragraph repeal, missing validity data, and conflicts. -/
theorem provision_validity_cases :
    let corpus : DatedReference.ProvisionWindow :=
      ⟨.corpus "demo_law", 20210101, none⟩
    let delayed : DatedReference.ProvisionWindow :=
      ⟨.provision "demo_law" ⟨5, 0⟩ [1], 20210701, none⟩
    let expiring : DatedReference.ProvisionWindow :=
      ⟨.provision "demo_law" ⟨6, 0⟩ [1], 20210101, some (20240701, .expired)⟩
    let rows := [corpus, delayed, expiring]
    DatedReference.resolveProvision rows "demo_law" ⟨5, 0⟩ [1] 20210301 =
      .determined .notYetInForce (.direct delayed) ∧
    DatedReference.resolveProvision rows "demo_law" ⟨5, 0⟩ [2] 20210301 =
      .determined .inForce (.inherited corpus) ∧
    DatedReference.resolveProvision rows "demo_law" ⟨6, 0⟩ [1, 2] 20240701 =
      .determined .expired (.inherited expiring) ∧
    DatedReference.resolveProvision rows "unknown_law" ⟨1, 0⟩ [] 20240701 =
      .unknown .missingValidityData ∧
    DatedReference.resolveProvision [corpus, corpus] "demo_law" ⟨1, 0⟩ [] 20240701 =
      .determined .inForce (.inherited corpus) := by decide

/-! Synthetic windows exercise the resolver independently of corpus enrollment. -/
open DatedReference in
example :
    let first : ProvisionWindow := ⟨.corpus "timeline", 20100101, some (20110101, .expired)⟩
    let later : ProvisionWindow := ⟨first.scope, 20120101, none⟩
    let adjacent : ProvisionWindow := ⟨first.scope, 20110101, none⟩
    let query := fun rows day => resolveProvision rows "timeline" ⟨1, 0⟩ [] day
    query [first, later] 20091231 = .unknown .unrecordedValidityPeriod ∧
    query [first, later] 20100101 = .determined .inForce (.inherited first) ∧
    query [first, later] 20100601 = .determined .inForce (.inherited first) ∧
    query [first, later] 20110101 = .determined .expired (.inherited first) ∧
    query [later, first] 20110601 = .determined .expired (.inherited first) ∧
    query [first, later] 20120101 = .determined .inForce (.inherited later) ∧
    query [later, first] 20130101 = .determined .inForce (.inherited later) ∧
    query [first, adjacent] 20110101 = .determined .inForce (.inherited adjacent) := by decide

open DatedReference in
example :
    let first : ProvisionWindow := ⟨.corpus "overlap", 20200101, some (20220101, .expired)⟩
    let overlap : ProvisionWindow := ⟨first.scope, 20210101, some (20230101, .repealed)⟩
    let sameStop : ProvisionWindow := ⟨first.scope, 20200101, some (20220101, .superseded)⟩
    let restart : ProvisionWindow := ⟨first.scope, 20220101, none⟩
    let query := fun rows day => resolveProvision rows "overlap" ⟨1, 0⟩ [] day
    query [first, overlap] 20210101 = .determined .inForce (.inherited overlap) ∧
    query [overlap, first] 20210101 = .determined .inForce (.inherited overlap) ∧
    query [first, first, overlap] 20220101 = .conflict ∧
    query [overlap, first] 20220101 = .conflict ∧
    query [first, overlap] 20230101 = .determined .repealed (.inherited overlap) ∧
    query [first, sameStop] 20210101 = query [sameStop, first] 20210101 ∧
    query [first, sameStop] 20220101 = .conflict ∧
    query [sameStop, restart, first] 20220101 = .determined .inForce (.inherited restart) := by decide

open DatedReference in
example :
    let first : ProvisionWindow := ⟨.corpus "parent", 20200101, some (20210101, .expired)⟩
    let later : ProvisionWindow := ⟨first.scope, 20220101, none⟩
    let adjacent : ProvisionWindow := ⟨first.scope, 20210101, none⟩
    let childScope : ValidityScope := .provision "parent" ⟨1, 0⟩ [1]
    let child : ProvisionWindow := ⟨childScope, 20200601, some (20230101, .expired)⟩
    let childLater : ProvisionWindow := ⟨childScope, 20220601, none⟩
    let childEarly : ProvisionWindow := ⟨childScope, 20200601, some (20201201, .expired)⟩
    let openChild : ProvisionWindow := ⟨childScope, 20200601, none⟩
    let exception : BoundaryException :=
      ⟨.retainedValidity, first.scope, childScope, 20210101, some 20220101, "fixture"⟩
    let narrower : BoundaryException :=
      ⟨.retainedValidity, first.scope, .provision "parent" ⟨1, 0⟩ [1, 1],
        20210101, some 20220101, "fixture-item"⟩
    let query := fun rows day => resolveProvision rows "parent" ⟨1, 0⟩ [1] day
    query [first, child, later] 20200601 = .conflict ∧
    query [child, later, first] 20210101 = .conflict ∧
    query [later, first, child] 20220101 = .conflict ∧
    query [first, child, adjacent] 20210101 = .determined .inForce (.direct child) ∧
    query [first, later, childEarly, childLater] 20210101 = .determined .expired (.direct childEarly) ∧
    query [childLater, childEarly, later, first] 20220601 = .determined .inForce (.direct childLater) ∧
    query [first, later, openChild] 20210601 = .determined .expired (.inherited first) ∧
    resolveProvisionWith (· == exception) [exception, exception] [later, child, child, first]
      "parent" ⟨1, 0⟩ [1] 20210101 = .determined .inForce (.direct child) ∧
    resolveProvisionWith (· == exception) [exception] [later, child, first]
      "parent" ⟨1, 0⟩ [1] 20220101 = .determined .inForce (.direct child) ∧
    resolveProvisionWith (fun _ => false) [exception] [later, child, first]
      "parent" ⟨1, 0⟩ [1] 20210101 = .conflict ∧
    resolveProvisionWith (· == narrower) [narrower] [later, child, first]
      "parent" ⟨1, 0⟩ [1, 1] 20210101 = .conflict := by decide

open DatedReference in
example :
    let parent : ProvisionWindow := ⟨.corpus "distant", 20100101, some (20110101, .expired)⟩
    let distant : ProvisionWindow := ⟨parent.scope, 20130101, some (20140101, .repealed)⟩
    let scope : ValidityScope := .provision "distant" ⟨1, 0⟩ []
    let early : ProvisionWindow := ⟨scope, 20091201, some (20100201, .expired)⟩
    let late : ProvisionWindow := ⟨scope, 20101201, some (20110201, .expired)⟩
    let half : BoundaryException := ⟨.earlyCommencement, parent.scope, scope,
      20091201, some 20091215, "first-part"⟩
    let rest : BoundaryException := ⟨.earlyCommencement, parent.scope, scope,
      20091215, some 20100101, "second-part"⟩
    let verify := fun ex => ex == half || ex == rest
    resolveProvision [parent, early, distant] "distant" ⟨1, 0⟩ [] 20100115 = .conflict ∧
    resolveProvisionWith verify [half, half] [parent, early, distant]
      "distant" ⟨1, 0⟩ [] 20100115 = .conflict ∧
    resolveProvisionWith verify [rest, half, half] [distant, early, parent]
      "distant" ⟨1, 0⟩ [] 20100115 = .determined .inForce (.direct early) ∧
    resolveProvision [parent, distant, late] "distant" ⟨1, 0⟩ [] 20101215 = .conflict := by decide

/-- Regression checks for ancestor-boundary containment and independently verified exceptions:
1. Whole-law repeal is consistent with or without an independent end date on a child;
2. Unverified late-end and early-start boundary overflows return `conflict`, even if an
   unverified exception carries an arbitrary `authorityRef` string;
3. Independently verified `retainedValidity` and `earlyCommencement` exceptions authorize
   only their target subtree and period without affecting sibling provisions;
4. Arbitrary-depth chains (`corpus` -> `[1]` -> `[1, 5]` -> `[1, 5, 4, 2]`) enforce the
   same containment, inheritance, conflict detection, and sibling isolation rules. -/
theorem ancestor_boundary_invariants :
    let corpusEnded : DatedReference.ProvisionWindow :=
      ⟨.corpus "demo_law", 20200101, some (20250101, .repealed)⟩
    let art10Open : DatedReference.ProvisionWindow :=
      ⟨.provision "demo_law" ⟨10, 0⟩ [], 20200101, none⟩
    let art10SameEnd : DatedReference.ProvisionWindow :=
      ⟨.provision "demo_law" ⟨10, 0⟩ [], 20200101, some (20250101, .repealed)⟩
    let art10EarlyExp : DatedReference.ProvisionWindow :=
      ⟨.provision "demo_law" ⟨10, 0⟩ [], 20200101, some (20240101, .expired)⟩
    let art10LateEnd : DatedReference.ProvisionWindow :=
      ⟨.provision "demo_law" ⟨10, 0⟩ [], 20200101, some (20260101, .expired)⟩
    let retainedEx : DatedReference.BoundaryException :=
      ⟨.retainedValidity, .corpus "demo_law", .provision "demo_law" ⟨10, 0⟩ [],
        20250101, some 20260101, "verified-authority-decision"⟩
    let verifyRetained : DatedReference.BoundaryException → Bool := fun ex => ex == retainedEx
    let corpus2021 : DatedReference.ProvisionWindow :=
      ⟨.corpus "demo_law", 20210101, none⟩
    let art10EarlyStart : DatedReference.ProvisionWindow :=
      ⟨.provision "demo_law" ⟨10, 0⟩ [], 20200701, none⟩
    let earlyEx : DatedReference.BoundaryException :=
      ⟨.earlyCommencement, .corpus "demo_law", .provision "demo_law" ⟨10, 0⟩ [],
        20200701, some 20210101, "verified-early-commencement"⟩
    let verifyEarly : DatedReference.BoundaryException → Bool := fun ex => ex == earlyEx
    -- Deep hierarchy: corpus -> para [1] (repealed 2025) -> item [1, 5] -> depth-4 [1, 5, 4, 2]
    let corpusOpen : DatedReference.ProvisionWindow :=
      ⟨.corpus "deep_law", 20200101, none⟩
    let para1Repealed : DatedReference.ProvisionWindow :=
      ⟨.provision "deep_law" ⟨6, 0⟩ [1], 20200101, some (20250101, .repealed)⟩
    let item15Late : DatedReference.ProvisionWindow :=
      ⟨.provision "deep_law" ⟨6, 0⟩ [1, 5], 20200101, some (20260101, .expired)⟩
    let item15Delayed : DatedReference.ProvisionWindow :=
      ⟨.provision "deep_law" ⟨6, 0⟩ [1, 5], 20210101, none⟩
    let deepEx : DatedReference.BoundaryException :=
      ⟨.retainedValidity, .provision "deep_law" ⟨6, 0⟩ [1], .provision "deep_law" ⟨6, 0⟩ [1, 5],
        20250101, some 20260101, "verified-deep-retention"⟩
    let verifyDeep : DatedReference.BoundaryException → Bool := fun ex => ex == deepEx
    -- 1. Whole-law repeal consistent with/without independent end date; earlier partial expiry works
    DatedReference.resolveProvision [corpusEnded, art10Open] "demo_law" ⟨10, 0⟩ [] 20250601 =
      .determined .repealed (.inherited corpusEnded) ∧
    DatedReference.resolveProvision [corpusEnded, art10SameEnd] "demo_law" ⟨10, 0⟩ [] 20250601 =
      .determined .repealed (.direct art10SameEnd) ∧
    DatedReference.resolveProvision [corpusEnded, art10EarlyExp] "demo_law" ⟨10, 0⟩ [] 20240601 =
      .determined .expired (.direct art10EarlyExp) ∧
    -- 2. Unverified late end date returns conflict (even with an unverified exception record)
    DatedReference.resolveProvision [corpusEnded, art10LateEnd] "demo_law" ⟨10, 0⟩ [] 20250601 =
      .conflict ∧
    DatedReference.resolveProvisionWith (fun _ => false) [retainedEx] [corpusEnded, art10LateEnd]
      "demo_law" ⟨10, 0⟩ [] 20250601 = .conflict ∧
    -- 3. Verified retainedValidity authorizes Art. 10 without affecting sibling Art. 11
    DatedReference.resolveProvisionWith verifyRetained [retainedEx] [corpusEnded, art10LateEnd]
      "demo_law" ⟨10, 0⟩ [] 20250601 = .determined .inForce (.direct art10LateEnd) ∧
    DatedReference.resolveProvisionWith verifyRetained [retainedEx] [corpusEnded, art10LateEnd]
      "demo_law" ⟨10, 0⟩ [] 20260101 = .determined .expired (.direct art10LateEnd) ∧
    DatedReference.resolveProvisionWith verifyRetained [retainedEx] [corpusEnded, art10LateEnd]
      "demo_law" ⟨11, 0⟩ [] 20250601 = .determined .repealed (.inherited corpusEnded) ∧
    -- 4. Earlier-than-ancestor start: conflict unverified; authorized when verified, sibling unaffected
    DatedReference.resolveProvision [corpus2021, art10EarlyStart] "demo_law" ⟨10, 0⟩ [] 20200901 =
      .conflict ∧
    DatedReference.resolveProvisionWith verifyEarly [earlyEx] [corpus2021, art10EarlyStart]
      "demo_law" ⟨10, 0⟩ [] 20200901 = .determined .inForce (.direct art10EarlyStart) ∧
    DatedReference.resolveProvisionWith verifyEarly [earlyEx] [corpus2021, art10EarlyStart]
      "demo_law" ⟨11, 0⟩ [] 20200901 = .determined .notYetInForce (.inherited corpus2021) ∧
    -- 5. Arbitrary depth (depth-4 `[1, 5, 4, 2]`): conflict, verified retention, sibling isolation, delayed inheritance
    DatedReference.resolveProvision [corpusOpen, para1Repealed, item15Late]
      "deep_law" ⟨6, 0⟩ [1, 5, 4, 2] 20250601 = .conflict ∧
    DatedReference.resolveProvisionWith verifyDeep [deepEx] [corpusOpen, para1Repealed, item15Late]
      "deep_law" ⟨6, 0⟩ [1, 5, 4, 2] 20250601 = .determined .inForce (.inherited item15Late) ∧
    DatedReference.resolveProvisionWith verifyDeep [deepEx] [corpusOpen, para1Repealed, item15Late]
      "deep_law" ⟨6, 0⟩ [1, 6, 1] 20250601 = .determined .repealed (.inherited para1Repealed) ∧
    DatedReference.resolveProvisionWith verifyDeep [deepEx] [corpusOpen, para1Repealed, item15Late]
      "deep_law" ⟨6, 0⟩ [2, 1] 20250601 = .determined .inForce (.inherited corpusOpen) ∧
    DatedReference.resolveProvision [corpusOpen, para1Repealed, item15Delayed]
      "deep_law" ⟨6, 0⟩ [1, 5, 4, 2] 20200601 = .determined .notYetInForce (.inherited item15Delayed) ∧
    DatedReference.resolveProvision [corpusOpen, para1Repealed, item15Delayed]
      "deep_law" ⟨6, 0⟩ [1, 5, 4, 2] 20250601 = .determined .repealed (.inherited para1Repealed) := by decide

/-- Regression checks for exact set-difference protrusion coverage:
1. Disjoint early child `[2024-01-01, 2024-07-01)` under `[2025-01-01, 2030-01-01)` with
   exception covering `[2024-01-01, 2024-07-01)` (exact `min(anc.begins, child.ending)`);
2. Disjoint post-termination child `[2026-01-01, 2027-01-01)` under `[2020-01-01, 2025-01-01)`
   with exception covering `[2026-01-01, 2027-01-01)` (exact `max(anc.ending, child.begins)`);
3. Chained consecutive extensions vs. gapped extensions;
4. Child protruding on both ends requiring both early and retained verified exceptions. -/
theorem disjoint_and_chained_boundary_exceptions :
    -- Case 1: Disjoint early child
    let anc1 : DatedReference.ProvisionWindow :=
      ⟨.corpus "early_law", 20250101, some (20300101, .repealed)⟩
    let child1 : DatedReference.ProvisionWindow :=
      ⟨.provision "early_law" ⟨10, 0⟩ [], 20240101, some (20240701, .expired)⟩
    let ex1 : DatedReference.BoundaryException :=
      ⟨.earlyCommencement, .corpus "early_law", .provision "early_law" ⟨10, 0⟩ [],
        20240101, some 20240701, "verified-disjoint-early"⟩
    let ex1Short : DatedReference.BoundaryException :=
      ⟨.earlyCommencement, .corpus "early_law", .provision "early_law" ⟨10, 0⟩ [],
        20240101, some 20240601, "verified-too-short"⟩
    let v1 : DatedReference.BoundaryException → Bool := fun ex => ex == ex1 || ex == ex1Short
    -- Case 2: Disjoint post-termination child
    let anc2 : DatedReference.ProvisionWindow :=
      ⟨.corpus "late_law", 20200101, some (20250101, .repealed)⟩
    let child2 : DatedReference.ProvisionWindow :=
      ⟨.provision "late_law" ⟨10, 0⟩ [], 20260101, some (20270101, .expired)⟩
    let ex2 : DatedReference.BoundaryException :=
      ⟨.retainedValidity, .corpus "late_law", .provision "late_law" ⟨10, 0⟩ [],
        20260101, some 20270101, "verified-disjoint-late"⟩
    let ex2Late : DatedReference.BoundaryException :=
      ⟨.retainedValidity, .corpus "late_law", .provision "late_law" ⟨10, 0⟩ [],
        20260201, some 20270101, "verified-late-start"⟩
    let v2 : DatedReference.BoundaryException → Bool := fun ex => ex == ex2 || ex == ex2Late
    -- Case 3: Chained consecutive extensions vs. gapped extensions
    let child3 : DatedReference.ProvisionWindow :=
      ⟨.provision "late_law" ⟨12, 0⟩ [], 20200101, some (20270101, .expired)⟩
    let extA : DatedReference.BoundaryException :=
      ⟨.retainedValidity, .corpus "late_law", .provision "late_law" ⟨12, 0⟩ [],
        20250101, some 20260101, "extension-1"⟩
    let extB : DatedReference.BoundaryException :=
      ⟨.retainedValidity, .corpus "late_law", .provision "late_law" ⟨12, 0⟩ [],
        20260101, some 20270101, "extension-2"⟩
    let extGap : DatedReference.BoundaryException :=
      ⟨.retainedValidity, .corpus "late_law", .provision "late_law" ⟨12, 0⟩ [],
        20260201, some 20270101, "extension-gapped"⟩
    let v3 : DatedReference.BoundaryException → Bool :=
      fun ex => ex == extA || ex == extB || ex == extGap
    -- Case 4: Both-ends protrusion
    let anc4 : DatedReference.ProvisionWindow :=
      ⟨.corpus "both_law", 20210101, some (20250101, .repealed)⟩
    let child4 : DatedReference.ProvisionWindow :=
      ⟨.provision "both_law" ⟨3, 0⟩ [], 20200101, some (20260101, .expired)⟩
    let ex4Early : DatedReference.BoundaryException :=
      ⟨.earlyCommencement, .corpus "both_law", .provision "both_law" ⟨3, 0⟩ [],
        20200101, some 20210101, "early-end"⟩
    let ex4Late : DatedReference.BoundaryException :=
      ⟨.retainedValidity, .corpus "both_law", .provision "both_law" ⟨3, 0⟩ [],
        20250101, some 20260101, "late-end"⟩
    let v4 : DatedReference.BoundaryException → Bool := fun ex => ex == ex4Early || ex == ex4Late
    -- Assertions for Case 1 (exact disjoint early span)
    DatedReference.resolveProvisionWith v1 [ex1] [anc1, child1] "early_law" ⟨10, 0⟩ [] 20240301 =
      .determined .inForce (.direct child1) ∧
    DatedReference.resolveProvisionWith v1 [ex1] [anc1, child1] "early_law" ⟨10, 0⟩ [] 20240701 =
      .determined .expired (.direct child1) ∧
    DatedReference.resolveProvisionWith v1 [ex1] [anc1, child1] "early_law" ⟨10, 0⟩ [] 20231231 =
      .determined .notYetInForce (.direct child1) ∧
    DatedReference.resolveProvisionWith v1 [ex1] [anc1, child1] "early_law" ⟨11, 0⟩ [] 20240301 =
      .determined .notYetInForce (.inherited anc1) ∧
    DatedReference.resolveProvisionWith v1 [ex1Short] [anc1, child1] "early_law" ⟨10, 0⟩ [] 20240301 =
      .conflict ∧
    -- Assertions for Case 2 (exact disjoint late span)
    DatedReference.resolveProvisionWith v2 [ex2] [anc2, child2] "late_law" ⟨10, 0⟩ [] 20250601 =
      .determined .notYetInForce (.direct child2) ∧
    DatedReference.resolveProvisionWith v2 [ex2] [anc2, child2] "late_law" ⟨10, 0⟩ [] 20260601 =
      .determined .inForce (.direct child2) ∧
    DatedReference.resolveProvisionWith v2 [ex2] [anc2, child2] "late_law" ⟨10, 0⟩ [] 20270101 =
      .determined .expired (.direct child2) ∧
    DatedReference.resolveProvisionWith v2 [ex2] [anc2, child2] "late_law" ⟨11, 0⟩ [] 20260601 =
      .determined .repealed (.inherited anc2) ∧
    DatedReference.resolveProvisionWith v2 [ex2Late] [anc2, child2] "late_law" ⟨10, 0⟩ [] 20260601 =
      .conflict ∧
    -- Assertions for Case 3 (chained vs. gapped extensions)
    DatedReference.resolveProvisionWith v3 [extA, extB] [anc2, child3] "late_law" ⟨12, 0⟩ [] 20250601 =
      .determined .inForce (.direct child3) ∧
    DatedReference.resolveProvisionWith v3 [extA, extB] [anc2, child3] "late_law" ⟨12, 0⟩ [] 20260601 =
      .determined .inForce (.direct child3) ∧
    DatedReference.resolveProvisionWith v3 [extA, extGap] [anc2, child3] "late_law" ⟨12, 0⟩ [] 20250601 =
      .conflict ∧
    -- Assertions for Case 4 (both-ends protrusion)
    DatedReference.resolveProvisionWith v4 [ex4Early] [anc4, child4] "both_law" ⟨3, 0⟩ [] 20200601 =
      .conflict ∧
    DatedReference.resolveProvisionWith v4 [ex4Late] [anc4, child4] "both_law" ⟨3, 0⟩ [] 20250601 =
      .conflict ∧
    DatedReference.resolveProvisionWith v4 [ex4Early, ex4Late] [anc4, child4] "both_law" ⟨3, 0⟩ [] 20200601 =
      .determined .inForce (.direct child4) ∧
    DatedReference.resolveProvisionWith v4 [ex4Early, ex4Late] [anc4, child4] "both_law" ⟨3, 0⟩ [] 20230101 =
      .determined .inForce (.direct child4) ∧
    DatedReference.resolveProvisionWith v4 [ex4Early, ex4Late] [anc4, child4] "both_law" ⟨3, 0⟩ [] 20250601 =
      .determined .inForce (.direct child4) ∧
    -- Case 5: 3-level early-commencement pilot ancestor + open-ended delayed child
    let pilotCorp : DatedReference.ProvisionWindow :=
      ⟨.corpus "pilot_law", 20250101, none⟩
    let pilotPara : DatedReference.ProvisionWindow :=
      ⟨.provision "pilot_law" ⟨1, 0⟩ [1], 20200101, some (20230101, .expired)⟩
    let pilotItem : DatedReference.ProvisionWindow :=
      ⟨.provision "pilot_law" ⟨1, 0⟩ [1, 1], 20210101, none⟩
    let pilotEx : DatedReference.BoundaryException :=
      ⟨.earlyCommencement, .corpus "pilot_law", .provision "pilot_law" ⟨1, 0⟩ [1],
        20200101, some 20230101, "pilot-auth"⟩
    let vPilot : DatedReference.BoundaryException → Bool := fun ex => ex == pilotEx
    DatedReference.resolveProvisionWith vPilot [pilotEx] [pilotCorp, pilotPara, pilotItem]
      "pilot_law" ⟨1, 0⟩ [1, 1] 20220601 = .determined .inForce (.direct pilotItem) ∧
    DatedReference.resolveProvisionWith vPilot [pilotEx] [pilotCorp, pilotPara, pilotItem]
      "pilot_law" ⟨1, 0⟩ [1, 1] 20240601 = .determined .expired (.inherited pilotPara) ∧
    -- Case 6: Standalone `authorizes` rejects a non-enclosing cross-law ancestor
    let otherAnc : DatedReference.ProvisionWindow := ⟨.corpus "OTHER_LAW", 20250101, none⟩
    let crossLawEx : DatedReference.BoundaryException :=
      ⟨.earlyCommencement, .corpus "OTHER_LAW", .provision "MY_LAW" ⟨1, 0⟩ [],
        20240101, some 20250101, "cross-law"⟩
    crossLawEx.authorizes (fun _ => true) otherAnc "MY_LAW" ⟨1, 0⟩ [] 20240601 = false ∧
    -- Case 7: Narrower item-only exception does NOT excuse a broader unauthorized paragraph window
    let narrowEx : DatedReference.BoundaryException :=
      ⟨.retainedValidity, .corpus "late_law", .provision "late_law" ⟨10, 0⟩ [1, 1],
        20250101, some 20260101, "item-only"⟩
    let broadPara : DatedReference.ProvisionWindow :=
      ⟨.provision "late_law" ⟨10, 0⟩ [1], 20200101, some (20260101, .expired)⟩
    DatedReference.resolveProvisionWith (fun ex => ex == narrowEx) [narrowEx] [anc2, broadPara]
      "late_law" ⟨10, 0⟩ [1, 1] 20250601 = .conflict := by decide

/-- A current edition starts at its recorded commencement, without requiring a
separate amendment event. Unrecorded earlier editions are not substituted. -/
theorem current_edition_commencement_boundaries :
    pinAt "company_law" 20240630 ⟨1, 0⟩ [] = none ∧
    (pinAt "company_law" 20240701 ⟨1, 0⟩ []).map TextPosition.corpusId =
      some "company_law" ∧
    pinAt "income_tax_impl" 20181231 ⟨6, 0⟩ [1, 5, 4] = none ∧
    (pinAt "income_tax_impl" 20190101 ⟨6, 0⟩ [1, 5, 4]).map TextPosition.path =
      some [1, 5, 4] ∧
    pinAt "income_tax_impl" 20190101 ⟨6, 0⟩ [1, 5, 5] = none ∧
    pinAt "unknown_law" 20240701 ⟨1, 0⟩ [] = none := by decide

/-- The three paragraphs preceding printed subdivision headings have no item
below them. No item number or deeper suffix can turn a heading into a provision. -/
theorem security_section_headings_not_item_paths (item : Nat) (rest : List Nat) :
    pinPath "civil_code_security_interp" ⟨36, 0⟩ (4 :: item :: rest) = none ∧
    pinPath "civil_code_security_interp" ⟨45, 0⟩ (3 :: item :: rest) = none ∧
    pinPath "civil_code_security_interp" ⟨52, 0⟩ (2 :: item :: rest) = none := by
  change TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeSecurityInterp.sec_36
      (4 :: item :: rest) = none ∧
    TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeSecurityInterp.sec_45
      (3 :: item :: rest) = none ∧
    TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeSecurityInterp.sec_52
      (2 :: item :: rest) = none
  have missing (s : Sec) (a : Nat) (hm : a :: item :: rest ∉ s.childPaths) :
      s.hasPath (a :: item :: rest) = false := by
    cases h : s.hasPath (a :: item :: rest) with
    | false => rfl
    | true => exact False.elim (hm (Sec.hasPath_deep_mem h))
  have h36 := missing Generated.CivilCodeSecurityInterp.sec_36 4 (by simp [Generated.CivilCodeSecurityInterp.sec_36])
  have h45 := missing Generated.CivilCodeSecurityInterp.sec_45 3 (by simp [Generated.CivilCodeSecurityInterp.sec_45])
  have h52 := missing Generated.CivilCodeSecurityInterp.sec_52 2 (by simp [Generated.CivilCodeSecurityInterp.sec_52])
  simp [TextPosition.ofPath?, h36, h45, h52]

/-- The affected paragraphs and nearby genuine items remain addressable after
subdivision headings are removed from the item inventory. -/
theorem security_section_heading_boundaries :
    (pinPath "civil_code_security_interp" ⟨36, 0⟩ [4]).map TextPosition.path = some [4] ∧
    (pinPath "civil_code_security_interp" ⟨45, 0⟩ [3]).map TextPosition.path = some [3] ∧
    (pinPath "civil_code_security_interp" ⟨52, 0⟩ [2]).map TextPosition.path = some [2] ∧
    (pinPath "civil_code_security_interp" ⟨45, 0⟩ [2, 3]).map TextPosition.path = some [2, 3] ∧
    (pinPath "civil_code_security_interp" ⟨54, 0⟩ [1, 4]).map TextPosition.path = some [1, 4] := by
  decide

private def legislationAmendment : Option Edition.Event :=
  Generated.EditionHistory.events.find? (·.id == "legislation_law_2023_amendment")

private def successorsInLegislationAmendment (position : Option TextPosition) :
    List (Nat × List Nat) :=
  ((legislationAmendment.map fun event =>
    position.toList.flatMap event.successors).getD []).map (fun pos => (pos.article.base, pos.path))

private def predecessorsInLegislationAmendment (position : Option TextPosition) :
    List (Nat × List Nat) :=
  ((legislationAmendment.map fun event =>
    position.toList.flatMap event.predecessors).getD []).map (fun pos => (pos.article.base, pos.path))

theorem legislation_edition_switch :
    pinAt "legislation_law" 20150314 ⟨61, 0⟩ [] = none ∧
    (pinAt "legislation_law" 20150315 ⟨61, 0⟩ []).map TextPosition.corpusId =
      some "legislation_law_2015" ∧
    (pinAt "legislation_law" 20230314 ⟨61, 0⟩ []).map TextPosition.corpusId =
      some "legislation_law_2015" ∧
    (pinAt "legislation_law" 20230315 ⟨65, 0⟩ []).map TextPosition.corpusId =
      some "legislation_law" := by decide

-- The two genuine edition scopes stay separately addressable across the 2023 cutover.
example :
    let old : DatedReference.ProvisionWindow :=
      ⟨.corpus "legislation_law_2015", 20150315, some (20230315, .superseded)⟩
    let current : DatedReference.ProvisionWindow := ⟨.corpus "legislation_law", 20230315, none⟩
    let query := fun corpus article day => (pinPath corpus ⟨article, 0⟩ []).map (resolveAt · day)
    query "legislation_law_2015" 61 20230314 = some (.determined .inForce (.inherited old)) ∧
    query "legislation_law_2015" 61 20230315 = some (.determined .superseded (.inherited old)) ∧
    query "legislation_law" 65 20230314 = some (.determined .notYetInForce (.inherited current)) ∧
    query "legislation_law" 65 20230315 = some (.determined .inForce (.inherited current)) := by decide

theorem legislation_renumbering_and_split :
    successorsInLegislationAmendment (pinPath "legislation_law_2015" ⟨61, 0⟩ []) =
      [(65, [])] ∧
    predecessorsInLegislationAmendment (pinPath "legislation_law" ⟨65, 0⟩ []) =
      [(61, [])] ∧
    successorsInLegislationAmendment (pinPath "legislation_law_2015" ⟨3, 0⟩ []) =
      [(3, []), (4, [])] ∧
    successorsInLegislationAmendment (pinPath "legislation_law_2015" ⟨72, 0⟩ []) =
      [(80, []), (81, [])] ∧
    successorsInLegislationAmendment (pinPath "legislation_law_2015" ⟨72, 0⟩ [1]) =
      [(80, [])] ∧
    predecessorsInLegislationAmendment (pinPath "legislation_law" ⟨81, 0⟩ [1]) =
      [(72, [2])] ∧
    predecessorsInLegislationAmendment (pinPath "legislation_law" ⟨81, 0⟩ [5]) =
      [(72, [6])] := by decide

/-- Edition selection on the day before and the day of the 2023 amendment. -/
theorem legislation_edition_cutover :
    (pinAt "legislation_law" 20230314 ⟨61, 0⟩ [3]).map TextPosition.corpusId =
      some "legislation_law_2015" ∧
    (pinAt "legislation_law" 20230315 ⟨65, 0⟩ [4]).map TextPosition.corpusId =
      some "legislation_law" := by decide

private def legislationOrigins (article : Nat) (path : List Nat) :
    Option (List (Nat × List Nat)) := do
  let event ← Generated.EditionHistory.events.find? (·.id == "legislation_law_2023_amendment")
  let target ← pinPath "legislation_law" ⟨article, 0⟩ path
  let origins ← event.origins? target
  return origins.map (fun p => (p.article.base, p.path))

/-- Paragraph-level view of the 2023 legislative amendment. Item 24 designates
Article 80 as a whole. Its sole paragraph may be addressed separately without
recording a second succession arc for the same text. -/
def legislationParagraphOrigins (article paragraph : Nat) : Option (List (Nat × List Nat)) := do
  if article == 80 && paragraph == 1 then
    guard ((pinPath "legislation_law" ⟨80, 0⟩ [1]).isSome &&
      (pinPath "legislation_law" ⟨80, 0⟩ [2]).isNone)
    let whole ← legislationOrigins 80 []
    let paragraphs := whole.filter (fun entry => !entry.2.isEmpty)
    if paragraphs.isEmpty then none else some paragraphs
  else legislationOrigins article [paragraph]

theorem legislation_paragraph_origins :
    legislationParagraphOrigins 80 1 = some [(72, [1])] ∧
    legislationParagraphOrigins 80 2 = none ∧
    (List.range 5).all (fun i =>
      legislationParagraphOrigins 81 (i + 1) == some [(72, [i + 2])]) = true := by decide

/-- Decision items 1, 19 and 24; the last two queries distinguish added from unrecorded. -/
theorem legislation_recorded_origins :
    legislationOrigins 3 [] = some [(3, [])] ∧ legislationOrigins 4 [] = some [(3, [])] ∧
    legislationOrigins 65 [] = some [(61, [])] ∧ legislationOrigins 65 [4] = some [] ∧
    legislationOrigins 81 [5] = some [(72, [6])] ∧
    legislationOrigins 64 [] = none := by decide

private def legislationAfter (n : Nat) : Option (List Nat) := do
  let event ← Generated.EditionHistory.events.find? (·.id == "legislation_law_2023_amendment")
  let old ← pinPath "legislation_law_2015" ⟨n, 0⟩ []
  let targets ← event.successors? old
  return targets.map (fun p => p.article.base)

theorem legislation_split_and_unknown_source :
    legislationAfter 3 = some [3, 4] ∧ legislationAfter 61 = some [65] ∧
    legislationAfter 72 = some [80, 81] ∧ legislationAfter 65 = none := by decide

end CnLaw.CorpusPosition
