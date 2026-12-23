import Lean.Elab.Command
import Lean.Elab.Import
import Lean.Parser.Syntax
import Lean.DeclarationRange
import Lean.Parser.Module

/-!
Inventory standard explicit theorem declarations from the compiled environment.

The Python verifier imports this tool and every project source module before
running `collectInventory`. Lean supplies the canonical declaration names and
source ranges; its own parser identifies `theorem` commands. Compiler-generated
theorems without declaration ranges and structure projections are outside this
explicit-declaration inventory. Arbitrary theorem-generating command macros are
not part of the supported source format.
-/

namespace CnLawAudit

open Lean Elab Command

/-- Track the option scope of supported commands. A `mutual` block handles its own options. -/
private partial def checkRecDepthCommand (path : System.FilePath) (fileMap : FileMap)
    (depth : Nat) (cmd : Syntax) : IO Nat := do
  match cmd.getKind with
  | ``Parser.Command.set_option =>
    if depth == 0 && cmd[1].getId == `maxRecDepth then
      let some start := cmd.getPos?
        | throw <| IO.userError s!"{path}: module-level set_option maxRecDepth has no source position"
      let pos := fileMap.toPosition start
      throw <| IO.userError
        s!"{path}:{pos.line}:{pos.column + 1}: module-level set_option maxRecDepth is forbidden"
    return depth
  | ``Parser.Command.namespace => return depth + cmd[1].getId.getNumParts
  | ``Parser.Command.section => return depth + max 1 cmd[2][0].getId.getNumParts
  | ``Parser.Command.end => return depth - max 1 cmd[1][0].getId.getNumParts
  | ``Parser.Command.in =>
    -- Lean expands `a in b` to an unnamed section containing both commands.
    let depth ← checkRecDepthCommand path fileMap (depth + 1) cmd[0]
    let depth ← checkRecDepthCommand path fileMap depth cmd[2]
    return depth - 1
  | _ => return depth

/-- Parse commands, module-system header flag, and check that none overrides the recursion limit. -/
private def parseCheckedFileWithModuleFlag (env : Environment) (path : System.FilePath) :
    IO (FileMap × Bool × Array Syntax) := do
  -- Match the source positions used by compiled declarations.
  let source := (← IO.FS.readFile path).replace "\r\n" "\n"
  let parsed ← Parser.testParseModule env path.toString source
  let isModule := !parsed[0][0].isNone
  let commands := parsed[1].getArgs
  let fileMap := source.toFileMap
  let mut depth := 0
  for cmd in commands do
    depth ← checkRecDepthCommand path fileMap depth cmd
  return (fileMap, isModule, commands)

/-- Parse commands and check that none overrides the module's recursion limit. -/
private def parseCheckedFile (env : Environment) (path : System.FilePath) :
    IO (FileMap × Array Syntax) := do
  let (fileMap, _, commands) ← parseCheckedFileWithModuleFlag env path
  return (fileMap, commands)

/-- The supported command subset contains no user-defined command elaborators. -/
private partial def theoremSpans (cmd : Syntax) (replay : Bool := false) (attributeMetadata : Bool := false)
    (compatibilityMetadata : Bool := false) :
    Except String (Array (Nat × Nat)) := do
  let kind := cmd.getKind
  if attributeMetadata && kind == ``Parser.Command.initialize then return #[]
  -- Lean's built-in module deprecation records metadata only; unlike an
  -- arbitrary command elaborator it cannot introduce a theorem.
  if kind == ``Parser.Command.deprecated_module then return #[]
  -- These two compatibility modules export aliases of canonical declarations,
  -- not new constants/proofs. Keeping actual Lean aliases also preserves the
  -- downstream simplifier's original names rather than inserting reducible wrappers.
  if compatibilityMetadata && kind == ``Parser.Command.export then return #[]
  -- The designated metadata module may declare the argument grammar of its
  -- auxiliary classification, versioned-mapping and deferral request attributes, not new
  -- theorem/command elaborators.
  if attributeMetadata && kind == ``Parser.Command.syntax &&
      #[`legal_auxiliary, `legal_versioned_mapping, `norm_verify_defer].contains cmd[5][0][3].getId &&
      cmd[9].getId == `attr then return #[]
  if kind == ``Parser.Command.declaration then
    let decl := cmd[1]
    if decl.isOfKind ``Parser.Command.theorem then
      if cmd[0][2][0].isOfKind ``Parser.Command.private then return #[]
      let some span := decl[1][0].getRange?
        | throw "Theorem declaration has no identifier source range"
      return #[(span.start.byteIdx, span.stop.byteIdx)]
    unless #[``Parser.Command.definition, ``Parser.Command.abbrev, ``Parser.Command.opaque,
        ``Parser.Command.instance, ``Parser.Command.example, ``Parser.Command.inductive,
        ``Parser.Command.classInductive, ``Parser.Command.structure].contains decl.getKind do
      throw s!"Unsupported declaration command: {decl.getKind}"
    return #[]
  if kind == ``Parser.Command.mutual then
    let mut result := #[]
    for child in cmd[1].getArgs do result := result ++ (← theoremSpans child replay attributeMetadata compatibilityMetadata)
    return result
  if kind == ``Parser.Command.in then
    return (← theoremSpans cmd[0] replay attributeMetadata compatibilityMetadata) ++ (← theoremSpans cmd[2] replay attributeMetadata compatibilityMetadata)
  if replay && #[``Parser.Command.eval, ``Parser.Command.evalBang, ``Parser.Command.check,
      ``Parser.Command.guardCmd].contains kind then
    return #[]
  unless #[``Parser.Command.moduleDoc, ``Parser.Command.namespace, ``Parser.Command.section,
      ``Parser.Command.end, ``Parser.Command.eoi, ``Parser.Command.open,
      ``Parser.Command.variable, ``Parser.Command.universe, ``Parser.Command.set_option,
      ``Parser.Command.attribute, ``Parser.Command.include, ``Parser.Command.omit].contains kind do
    throw s!"Unsupported source command for theorem inventory: {kind}"
  return #[]

/-- Replays may use anonymous assertions and private helpers. Public theorems must be audited. -/
def checkReplayDeclarations (env : Environment) (paths : Array System.FilePath) : IO Unit := do
  for path in paths do
    let (fileMap, commands) ← parseCheckedFile env path
    for cmd in commands do
      match theoremSpans cmd (replay := true) with
      | .error message => throw <| IO.userError s!"{path}: {message}"
      | .ok spans =>
        if let some (start, _) := spans[0]? then
          let pos := fileMap.toPosition ⟨start⟩
          throw <| IO.userError <| s!"{path}:{pos.line}:{pos.column + 1}: public theorem in judgment replay. " ++
            "Move it to an audited module or use an anonymous example."

/-- Read an audit manifest using Lean's parser, without executing its commands. -/
def parseAudit (env : Environment) (auditPath : System.FilePath) : IO (Array Name) := do
  let (_, commands) ← parseCheckedFile env auditPath
  let mut audited := #[]
  for cmd in commands do
    if cmd.isOfKind ``Parser.Command.moduleDoc || cmd.isOfKind ``Parser.Command.eoi then
      continue
    unless cmd.isOfKind ``Parser.Command.printAxioms do
      throw <| IO.userError s!"Unsupported command in axiom audit manifest: {cmd.getKind}"
    let name := cmd[2].getId
    audited := audited.push <| name.replacePrefix `_root_ .anonymous
  return audited

private abbrev ByteSpan := Nat × Nat

/-- Emit one JSON inventory of explicit public theorems and active audit commands. -/
def collectInventory (root : System.FilePath) (modules : Array Name)
    (auditPath : System.FilePath) (replayPaths : Array System.FilePath := #[]) : CommandElabM Unit := do
  let env ← getEnv
  liftIO <| checkReplayDeclarations env replayPaths
  let imported := Std.HashSet.ofArray env.header.moduleNames
  let mut sources : Std.HashMap Name FileMap := {}
  let mut expectedSpans : Std.HashMap Name (Std.HashMap ByteSpan (Option ByteSpan)) := {}
  for mod in modules do
    unless imported.contains mod do
      throwError "Project source module was not imported for inventory: {mod}"
  -- Source parsing reads the same immutable environment for every module.
  -- Use Lean's worker pool and join in input order, keeping every diagnostic.
  let scans ← liftIO <| modules.mapM fun mod => IO.asTask do
    let path := (mod.components.foldl (fun path part => path / part.getString!) root).addExtension "lean"
    let (fileMap, commands) ← parseCheckedFile env path
    let mut spans : Std.HashMap ByteSpan (Option ByteSpan) := {}
    for cmd in commands do
      match theoremSpans cmd (attributeMetadata := mod == `CnLaw.Kernel.LegalModel.Attributes)
        (compatibilityMetadata := mod == `CnLaw.Kernel.TemporalValidity ||
          mod == `CnLaw.Generated.DatedReferenceData) with
      | .error message => throw <| IO.userError s!"{mod}: {message}"
      | .ok found =>
        for id in found do
          -- A top-level theorem already has a complete, error-free command
          -- parse. For wrappers such as `mutual` and `… in`, keep checking
          -- the compiler's inner declaration separately below.
          let whole := if cmd.isOfKind ``Parser.Command.declaration then
            cmd.getRange? |>.map fun r => (r.start.byteIdx, r.stop.byteIdx)
          else none
          spans := spans.insert id whole
    return (fileMap, spans)
  for mod in modules, scan in scans do
    let (fileMap, spans) ← liftIO <| IO.ofExcept scan.get
    sources := sources.insert mod fileMap
    expectedSpans := expectedSpans.insert mod spans

  let mut entries : Array (String × String) := #[]
  let mut coveredSpans : Std.HashSet (Name × ByteSpan) := {}
  let mut ignoredWithoutRange := 0
  for (name, ci) in env.constants do
    -- The one attribute-registration module may use initialize, but it must not
    -- produce any theorem or axiom (including private or generated ones).
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == `CnLaw.Kernel.LegalModel.Attributes then
        if ci.isTheorem || (match ci with | .axiomInfo _ => true | _ => false) then
          throwError "Attribute metadata module must not produce theorem or axiom: {name}"
    unless ci.isTheorem && !isPrivateName name && !env.isProjectionFn name do
      continue
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    let some fileMap := sources[mod]? | continue
    let some ranges ← findDeclarationRangesCore? name
      | ignoredWithoutRange := ignoredWithoutRange + 1
        continue
    let span := ((fileMap.ofPosition ranges.selectionRange.pos).byteIdx,
      (fileMap.ofPosition ranges.selectionRange.endPos).byteIdx)
    let some whole := expectedSpans[mod]![span]?
      | throwError "Public theorem {name} in {mod} has no corresponding explicit source declaration"
    let start := (fileMap.ofPosition ranges.range.pos).byteIdx
    let stop := (fileMap.ofPosition ranges.range.endPos).byteIdx
    -- Reuse the parsed command only if both the identifier and the full
    -- declaration range agree with the compiled metadata in this module.
    -- Standalone parsing starts at column zero, which can affect layout.
    if ranges.range.pos.column != 0 || whole != some (start, stop) then
      let some snippet := String.fromUTF8? (fileMap.source.toUTF8.extract start stop)
        | throwError "Invalid UTF-8 declaration range for {name} in {mod}"
      match Parser.runParserCategory env `command snippet with
      | .error message =>
          throwError "Could not parse declaration range for {name} in {mod}: {message}"
      | .ok stx =>
          unless stx.isOfKind ``Parser.Command.declaration &&
              stx[1].isOfKind ``Parser.Command.theorem do
            throwError "Unsupported public theorem declaration for {name} in {mod}: {stx.getKind}"
    entries := entries.push (name.toString, mod.toString)
    coveredSpans := coveredSpans.insert (mod, span)

  for mod in modules do
    for (span, _) in expectedSpans[mod]! do
      unless coveredSpans.contains (mod, span) do
        throwError "Explicit theorem in {mod} at byte {span.1} is missing from the compiled inventory"

  let sortedEntries := entries.qsort fun a b => a.1 < b.1
  let theorems := sortedEntries.map fun (name, mod) => Json.mkObj [
    ("name", toJson name), ("module", toJson mod)]
  let audited ← liftIO <| parseAudit env auditPath
  let result := Json.mkObj [
    ("theorems", toJson theorems),
    ("audited", toJson <| audited.map Name.toString),
    ("ignored_without_range", toJson ignoredWithoutRange)]
  liftIO <| IO.println result.compress

private def parseModuleName (raw : String) : Except String Name := do
  if raw.isEmpty then
    throw "Empty module name in JSON request"
  let parts := raw.splitOn "."
  if parts.any String.isEmpty then
    throw s!"Malformed module name in JSON request: {raw}"
  return parts.foldl (fun acc part => Name.str acc part) .anonymous

/-- Read an array of dot-separated Lean module names from a JSON request file. -/
def readModuleNamesFile (reqPath : System.FilePath) : IO (Array Name) := do
  let raw ← IO.FS.readFile reqPath
  let payload ← match Json.parse raw with
    | .ok j => pure j
    | .error err => throw <| IO.userError s!"Invalid JSON module list: {err}"
  let entries ← match payload.getArr? with
    | .ok arr => pure arr
    | .error err => throw <| IO.userError s!"Expected JSON array of module names: {err}"
  let mut names : Array Name := #[]
  for entry in entries do
    let s ← match entry.getStr? with
      | .ok v => pure v
      | .error err => throw <| IO.userError s!"Expected string module name: {err}"
    match parseModuleName s with
    | .ok name => names := names.push name
    | .error err => throw <| IO.userError err
  return names

/-- File-backed wrapper around `collectInventory` so arbitrarily large module lists
    never embed giant `#[...]` syntax literals that exceed Lean elaboration recursion depth. -/
def collectInventoryFile (reqPath : System.FilePath) : CommandElabM Unit := do
  let raw ← liftIO <| IO.FS.readFile reqPath
  let payload ← match Json.parse raw with
    | .ok j => pure j
    | .error err => throwError "Invalid JSON request for collectInventoryFile: {err}"
  let rootStr ← match payload.getObjValAs? String "root" with
    | .ok s => pure s
    | .error err => throwError "Missing 'root' in collectInventoryFile request: {err}"
  let auditStr ← match payload.getObjValAs? String "audit" with
    | .ok s => pure s
    | .error err => throwError "Missing 'audit' in collectInventoryFile request: {err}"
  let moduleJson ← match payload.getObjVal? "modules" with
    | .ok v => pure v
    | .error err => throwError "Missing 'modules' in collectInventoryFile request: {err}"
  let moduleArr ← match moduleJson.getArr? with
    | .ok arr => pure arr
    | .error err => throwError "Expected 'modules' array in collectInventoryFile request: {err}"
  let mut modules : Array Name := #[]
  for entry in moduleArr do
    let s ← match entry.getStr? with
      | .ok v => pure v
      | .error err => throwError "Expected string module name in collectInventoryFile: {err}"
    match parseModuleName s with
    | .ok name => modules := modules.push name
    | .error err => throwError "{err}"
  let mut replayPaths : Array System.FilePath := #[]
  match payload.getObjVal? "replays" with
  | .error _ => pure ()
  | .ok replayJson =>
    let replayArr ← match replayJson.getArr? with
      | .ok arr => pure arr
      | .error err => throwError "Expected 'replays' array in collectInventoryFile request: {err}"
    for entry in replayArr do
      let s ← match entry.getStr? with
        | .ok v => pure v
        | .error err => throwError "Expected string replay path in collectInventoryFile: {err}"
      replayPaths := replayPaths.push (System.FilePath.mk s)
  collectInventory (System.FilePath.mk rootStr) modules (System.FilePath.mk auditStr) replayPaths

private def allowedKernelAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

private def declVisibilityKind (cmd : Syntax) : Option SyntaxNodeKind :=
  let vis := cmd[0][2]
  if vis.isNone then none else some vis[0].getKind

private def isExplicitPublicTheorem (cmd : Syntax) (isModule : Bool) (inPublicSection : Bool) : Bool :=
  match declVisibilityKind cmd with
  | some k =>
      if k == ``Parser.Command.private then false
      else if k == ``Parser.Command.public then true
      else !isModule || inPublicSection
  | none => !isModule || inPublicSection

/-- Extract byte spans of explicit public `theorem` declarations from a parsed command,
    respecting Lean 4 `module` implicit-private visibility and `public section` scopes. -/
private partial def explicitPublicTheoremSpans (cmd : Syntax) (isModule : Bool)
    (inPublicSection : Bool) : Array (Nat × Nat) :=
  let kind := cmd.getKind
  if kind == ``Parser.Command.declaration then
    let decl := cmd[1]
    if decl.isOfKind ``Parser.Command.theorem then
      if !isExplicitPublicTheorem cmd isModule inPublicSection then #[]
      else
        match decl[1][0].getRange? with
        | some span => #[(span.start.byteIdx, span.stop.byteIdx)]
        | none => #[]
    else #[]
  else if kind == ``Parser.Command.mutual then
    cmd[1].getArgs.foldl (fun acc child => acc ++ explicitPublicTheoremSpans child isModule inPublicSection) #[]
  else if kind == ``Parser.Command.in then
    -- `public section in cmd` exports only the nested command, including chained `in`s.
    let opensPublic := cmd[0].isOfKind ``Parser.Command.section && !cmd[0][0][1].isNone
    explicitPublicTheoremSpans cmd[0] isModule inPublicSection ++
      explicitPublicTheoremSpans cmd[2] isModule (inPublicSection || opensPublic)
  else #[]

/-- Walk top-level commands while tracking `public section` / `section` / `namespace` / `end` scopes. -/
private def collectExplicitPublicTheoremSpans (commands : Array Syntax) (isModule : Bool) :
    Array (Nat × Nat) := Id.run do
  let mut spans : Array (Nat × Nat) := #[]
  let mut publicStack : Array Bool := #[]
  for cmd in commands do
    let inPublic := publicStack.back?.getD false
    match cmd.getKind with
    | ``Parser.Command.section =>
        let isPubSec := !cmd[0][1].isNone
        let count := max 1 cmd[2][0].getId.getNumParts
        for _ in [:count] do
          publicStack := publicStack.push (inPublic || isPubSec)
    | ``Parser.Command.namespace =>
        let count := max 1 cmd[1].getId.getNumParts
        for _ in [:count] do
          publicStack := publicStack.push inPublic
    | ``Parser.Command.end =>
        let count := max 1 cmd[1][0].getId.getNumParts
        for _ in [:count] do
          if !publicStack.isEmpty then
            publicStack := publicStack.pop
    | _ =>
        spans := spans ++ explicitPublicTheoremSpans cmd isModule inPublic
  return spans

/-- Emit JSON inventory of explicit public theorems across arbitrary compiled modules
    (used for the independent verification layer such as `CnLawNormVerify` and advisory
    `CnLaw.Generated.*.NormVerify` modules, without coupling them to `CnLaw/AxiomAudit.lean`).
    Fails closed if any target module is missing from imports, fails to parse, declares
    a custom `axiom`, omits an explicit source theorem, or has ANY theorem constant
    (including private, implicitly-private `module`, `_private.*`, projection, or range-less
    generated theorems) depending on an axiom outside `{propext, Classical.choice, Quot.sound}`. -/
def collectModuleTheorems (root : System.FilePath) (modules : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut sources : Std.HashMap Name FileMap := {}
  let mut expectedSpans : Std.HashMap Name (Array (Nat × Nat)) := {}
  for mod in modules do
    unless env.header.moduleNames.contains mod do
      throwError "Target module was not imported for theorem inventory: {mod}"
    let path := (mod.components.foldl (fun path part => path / part.getString!) root).addExtension "lean"
    let (fileMap, isModule, commands) ← liftIO <| parseCheckedFileWithModuleFlag env path
    sources := sources.insert mod fileMap
    expectedSpans := expectedSpans.insert mod (collectExplicitPublicTheoremSpans commands isModule)

  let mut entries : Array (Name × Name) := #[]
  let mut coveredSpans : Std.HashMap Name (Array (Nat × Nat)) := {}
  let mut ignoredWithoutRange := 0
  let mut kernelAuditedTheorems := 0
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless modules.contains mod do continue
    if (match ci with | .axiomInfo _ => true | _ => false) then
      throwError "Custom axiom declaration in audited module {mod}: {name}"
    unless ci.isTheorem do
      continue
    -- Kernel-audit EVERY theorem constant in the audited modules regardless of name or source range.
    kernelAuditedTheorems := kernelAuditedTheorems + 1
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowedKernelAxioms.contains ax do
        throwError "Disallowed axiom '{ax}' used by theorem constant {name} in {mod}"
    let some ranges ← findDeclarationRangesCore? name
      | if !isPrivateName name && !env.isProjectionFn name then
          ignoredWithoutRange := ignoredWithoutRange + 1
        continue
    let fileMap := sources[mod]!
    let span := ((fileMap.ofPosition ranges.selectionRange.pos).byteIdx,
      (fileMap.ofPosition ranges.selectionRange.endPos).byteIdx)
    if (expectedSpans.getD mod #[]).contains span then
      let bytes := fileMap.source.toUTF8.extract
        (fileMap.ofPosition ranges.range.pos).byteIdx
        (fileMap.ofPosition ranges.range.endPos).byteIdx
      let some snippet := String.fromUTF8? bytes
        | throwError "Invalid UTF-8 declaration range for {name} in {mod}"
      match Parser.runParserCategory env `command snippet with
      | .error message =>
          throwError "Could not parse declaration range for {name} in {mod}: {message}"
      | .ok stx =>
          unless stx.isOfKind ``Parser.Command.declaration &&
              stx[1].isOfKind ``Parser.Command.theorem &&
              !stx[0][2][0].isOfKind ``Parser.Command.private do
            throwError "Unsupported public theorem declaration for {name} in {mod}: {stx.getKind}"
          entries := entries.push (name, mod)
          coveredSpans := coveredSpans.insert mod ((coveredSpans.getD mod #[]).push span)
    else if !isPrivateName name && !env.isProjectionFn name then
      throwError "Unsupported public theorem declaration for {name} in {mod}: no corresponding explicit source theorem"

  for mod in modules do
    for span in expectedSpans.getD mod #[] do
      unless (coveredSpans.getD mod #[]).contains span do
        throwError "Explicit public theorem in {mod} at byte {span.1} is missing from compiled inventory"

  let sortedEntries := entries.qsort fun a b => a.1.toString < b.1.toString
  -- `#print axioms` accepts source identifiers but reports canonical names.
  -- Quote each component to keep identifiers such as «end» valid even across imports.
  let theorems := sortedEntries.map fun (name, mod) => Json.mkObj [
    ("name", toJson name.toString),
    ("print_name", toJson (Name.toStringWithSep "." true name (fun _ => true))),
    ("module", toJson mod.toString)]
  let result := Json.mkObj [
    ("modules", toJson <| modules.map Name.toString),
    ("theorems", toJson theorems),
    ("ignored_without_range", toJson ignoredWithoutRange),
    ("kernel_audited_theorem_constants", toJson kernelAuditedTheorems)]
  liftIO <| IO.println result.compress

private partial def firstAttrToken : Syntax → Array String
  | .atom _ val => #[val]
  | .ident _ _ val _ => #[val.toString]
  | .node _ _ args => args.foldl (fun acc a => if acc.isEmpty then firstAttrToken a else acc) #[]
  | .missing => #[]

private partial def collectAttrNames (stx : Syntax) : Array String :=
  let here :=
    if stx.getKind == ``Parser.Term.attrInstance then
      let attr := stx[1]
      if attr.getKind == ``Parser.Attr.simple then
        #[attr[0].getId.toString]
      else
        firstAttrToken attr
    else #[]
  match stx with
  | .node _ _ args => args.foldl (fun acc a => acc ++ collectAttrNames a) here
  | _ => here

/-- Parse Lean import headers from a JSON request file `{"root": "...", "paths": [...]}`
    using Lean's own `Lean.Elab.parseImports`. -/
def collectModuleImportsFile (reqPath : System.FilePath) : CommandElabM Unit := do
  let raw ← liftIO <| IO.FS.readFile reqPath
  let payload ← match Json.parse raw with
    | .ok j => pure j
    | .error err => throwError "Invalid JSON request for collectModuleImportsFile: {err}"
  let rootStr ← match payload.getObjValAs? String "root" with
    | .ok s => pure s
    | .error err => throwError "Missing 'root' in collectModuleImportsFile request: {err}"
  let paths ← match payload.getObjValAs? (Array String) "paths" with
    | .ok ps => pure ps
    | .error err => throwError "Missing 'paths' in collectModuleImportsFile request: {err}"
  let root : System.FilePath := rootStr
  let mut rows : List (String × Json) := []
  for rel in paths do
    let path := root / rel
    let source := (← liftIO <| IO.FS.readFile path).replace "\r\n" "\n"
    let (imps, _, _) ← liftIO <| Lean.Elab.parseImports source (some path.toString)
    let mods := imps.map fun (imp : Import) => imp.module.toString
    rows := (rel, toJson mods) :: rows
  liftIO <| IO.println (Json.mkObj rows.reverse).compress

/-- Parse Lean attribute names from a JSON request file `[{"label": "...", "source": "..."}, ...]`
    using Lean's own module parser. Callers importing `CnLaw.Kernel.LegalModel.Attributes` get
    full support for custom parametric attributes such as `@[legal_auxiliary "..."]`.
    If an individual entry uses module-local syntax that fails standalone parsing, emit `null`
    for that entry so the caller can apply a safe fallback without aborting the batch. -/
def collectSourceAttributesFile (reqPath : System.FilePath) : CommandElabM Unit := do
  let env ← getEnv
  let raw ← liftIO <| IO.FS.readFile reqPath
  let payload ← match Json.parse raw with
    | .ok j => pure j
    | .error err => throwError "Invalid JSON request for collectSourceAttributesFile: {err}"
  let entries ← match payload.getArr? with
    | .ok arr => pure arr
    | .error err => throwError "Expected JSON array for collectSourceAttributesFile: {err}"
  let mut rows : List (String × Json) := []
  for entry in entries do
    let label ← match entry.getObjValAs? String "label" with
      | .ok s => pure s
      | .error err => throwError "Missing 'label' in collectSourceAttributesFile entry: {err}"
    let rawSource ← match entry.getObjValAs? String "source" with
      | .ok s => pure s
      | .error err => throwError "Missing 'source' in collectSourceAttributesFile entry: {err}"
    let source := rawSource.replace "\r\n" "\n"
    let parsedOpt ← liftIO <|
      try
        let stx ← Parser.testParseModule env label source
        pure (some stx)
      catch _ =>
        pure none
    match parsedOpt with
    | some parsed =>
        let mut uniq : Array String := #[]
        for attr in collectAttrNames parsed do
          unless uniq.contains attr do
            uniq := uniq.push attr
        rows := (label, toJson uniq) :: rows
    | none =>
        rows := (label, Json.null) :: rows
  liftIO <| IO.println (Json.mkObj rows.reverse).compress

/-- Parse Lean import headers from an in-memory JSON request file
    `[{"label": "...", "source": "..."}, ...]` using `Lean.Elab.parseImports`. -/
def collectSourceImportsFile (reqPath : System.FilePath) : CommandElabM Unit := do
  let raw ← liftIO <| IO.FS.readFile reqPath
  let payload ← match Json.parse raw with
    | .ok j => pure j
    | .error err => throwError "Invalid JSON request for collectSourceImportsFile: {err}"
  let entries ← match payload.getArr? with
    | .ok arr => pure arr
    | .error err => throwError "Expected JSON array for collectSourceImportsFile: {err}"
  let mut rows : List (String × Json) := []
  for entry in entries do
    let label ← match entry.getObjValAs? String "label" with
      | .ok s => pure s
      | .error err => throwError "Missing 'label' in collectSourceImportsFile entry: {err}"
    let rawSource ← match entry.getObjValAs? String "source" with
      | .ok s => pure s
      | .error err => throwError "Missing 'source' in collectSourceImportsFile entry: {err}"
    let source := rawSource.replace "\r\n" "\n"
    let (imps, _, _) ← liftIO <| Lean.Elab.parseImports source (some label)
    let mods := imps.map fun (imp : Import) => imp.module.toString
    rows := (label, toJson mods) :: rows
  liftIO <| IO.println (Json.mkObj rows.reverse).compress

private partial def collectDeclKinds (cmd : Syntax) : (Bool × Bool) :=
  let kind := cmd.getKind
  if kind == ``Parser.Command.declaration then
    let dk := cmd[1].getKind
    if dk == ``Parser.Command.theorem then (true, false)
    else if #[``Parser.Command.definition, ``Parser.Command.abbrev, ``Parser.Command.opaque,
        ``Parser.Command.instance, ``Parser.Command.inductive, ``Parser.Command.classInductive,
        ``Parser.Command.structure].contains dk then (false, true)
    else (false, false)
  else if kind == ``Parser.Command.mutual then
    cmd[1].getArgs.foldl (fun (ht, hd) child =>
      let (ct, cd) := collectDeclKinds child
      (ht || ct, hd || cd)) (false, false)
  else if kind == ``Parser.Command.in then
    let (t1, d1) := collectDeclKinds cmd[0]
    let (t2, d2) := collectDeclKinds cmd[2]
    (t1 || t2, d1 || d2)
  else (false, false)

/-- Parse Lean attribute names AND declaration summary (whether the module declares theorems
    and/or non-theorem authored declarations) from `[{"label": "...", "source": "..."}, ...]`.
    Emits `null` for entries that fail standalone parsing so callers can apply a safe fallback. -/
def collectSourceSummaryFile (reqPath : System.FilePath) : CommandElabM Unit := do
  let env ← getEnv
  let raw ← liftIO <| IO.FS.readFile reqPath
  let payload ← match Json.parse raw with
    | .ok j => pure j
    | .error err => throwError "Invalid JSON request for collectSourceSummaryFile: {err}"
  let entries ← match payload.getArr? with
    | .ok arr => pure arr
    | .error err => throwError "Expected JSON array for collectSourceSummaryFile: {err}"
  let mut rows : List (String × Json) := []
  for entry in entries do
    let label ← match entry.getObjValAs? String "label" with
      | .ok s => pure s
      | .error err => throwError "Missing 'label' in collectSourceSummaryFile entry: {err}"
    let rawSource ← match entry.getObjValAs? String "source" with
      | .ok s => pure s
      | .error err => throwError "Missing 'source' in collectSourceSummaryFile entry: {err}"
    let source := rawSource.replace "\r\n" "\n"
    let parsedOpt ← liftIO <|
      try
        let stx ← Parser.testParseModule env label source
        pure (some stx)
      catch _ =>
        pure none
    match parsedOpt with
    | some parsed =>
        let mut uniq : Array String := #[]
        for attr in collectAttrNames parsed do
          unless uniq.contains attr do
            uniq := uniq.push attr
        let mut hasTheorem := false
        let mut hasNonTheoremDecl := false
        for cmd in parsed[1].getArgs do
          let (ht, hd) := collectDeclKinds cmd
          hasTheorem := hasTheorem || ht
          hasNonTheoremDecl := hasNonTheoremDecl || hd
        rows := (label, Json.mkObj [
          ("attrs", toJson uniq),
          ("has_theorem", toJson hasTheorem),
          ("has_non_theorem_decl", toJson hasNonTheoremDecl)
        ]) :: rows
    | none =>
        rows := (label, Json.null) :: rows
  liftIO <| IO.println (Json.mkObj rows.reverse).compress

end CnLawAudit
