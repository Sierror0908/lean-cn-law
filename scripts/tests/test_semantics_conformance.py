"""Regression probes for the compiled architecture audit, using isolated fixture modules."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
MODULE = "CnLaw.Semantics.Shared.ArchitectureTestFixture"


class ConformanceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(["lake", "build", "CnLawNormVerify.Conformance", "CnLawNormVerify.Discovery", "CnLawNormVerify.Adapter", "CnLaw.Kernel.LegalModel.Attributes"], cwd=ROOT, check=True)

    def audit(self, body, discover=False):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / (MODULE.replace(".", "/") + ".lean")
            source.parent.mkdir(parents=True)
            for entry in (ROOT / ".lake/build/lib/lean/CnLaw").iterdir():
                if entry.name != "Semantics":
                    (root / "CnLaw" / entry.name).symlink_to(entry)
            (source.parent / "ActionVocabulary.olean").symlink_to(
                ROOT / ".lake/build/lib/lean/CnLaw/Semantics/Shared/ActionVocabulary.olean")
            source.write_text("import CnLaw.Kernel.LegalModel.Attributes\nimport CnLaw.Semantics.Shared.ActionVocabulary\nopen CnLaw\n" + body)
            subprocess.run(["lake", "env", "lean", "--root=" + tmp, "-o", str(source.with_suffix(".olean")), str(source)],
                           cwd=ROOT, check=True, capture_output=True, text=True)
            driver = root / "Audit.lean"
            driver.write_text("import " + MODULE + "\n" +
                              "import CnLawNormVerify.Discovery\n#eval discoverNormVerify\n" if discover else
                              "import " + MODULE + "\n" +
                              "import CnLawNormVerify.Conformance\n" +
                              f'\n#eval auditSemantics ["{MODULE}"] "{tmp}"\n')
            env = os.environ.copy()
            env["LEAN_PATH"] = tmp + os.pathsep + subprocess.check_output(
                ["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
            return subprocess.run(["lean", str(driver)], cwd=ROOT, env=env,
                                  capture_output=True, text=True)

    def test_shared_requires_classification_and_bound_models(self):
        result = self.audit('''
namespace Probe
def unbound : Nat := 3
@[legal_auxiliary "pure arithmetic"] def helper (x : Nat) := x + 1
@[legal_model] def markedButUnbound : Nat := 7
private def privateUnbound : Nat := 8
end Probe
''')
        self.assertNotEqual(result.returncode, 0)
        for message in ("Probe.unbound: unclassified", "Probe.markedButUnbound: no complete",
                        "privateUnbound: unclassified", "REVIEW auxiliary Probe.helper"):
            self.assertIn(message, result.stdout)

    def test_pending_source_and_pure_helper(self):
        result = self.audit('''
namespace Probe
@[legal_auxiliary "pure arithmetic"] def helper (x : Nat) := x + 1
@[legal_source] def pendingSource : LawSource.SourceText :=
  ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "Synthetic text"⟩
end Probe
''')
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_complete_model_and_missing_reading(self):
        body = """
namespace Probe
@[legal_model] def threshold : Nat := 3
@[legal_model] def binding : LegalModel Nat :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "Synthetic text"⟩
     methods := [.literal]
     conclusion := "Synthetic threshold"
     scopeNote := "Synthetic scope" }, threshold⟩
end Probe
"""
        good = self.audit(body)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        bad = self.audit(body.replace('conclusion := "Synthetic threshold"', 'conclusion := ""'))
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("incomplete interpretation/source", bad.stdout)

    def test_enumeration_requires_exact_source_bound_mapping(self):
        body = """
namespace Probe
@[legal_model] def listed : List Nat := [1, 2]
@[legal_model] def binding : LegalModel (List Nat) :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "one and two"⟩
     methods := [.literal]
     conclusion := "Two enumerated values"
     scopeNote := "Synthetic scope" }, listed⟩
"""
        mapping = """
@[legal_model] def completeMap : LegalModel.EnumerationMapping binding :=
  { entries := [("one", [1]), ("two", [2])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }
"""
        good = self.audit(body + mapping + "end Probe")
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        absent = self.audit(body + "end Probe")
        self.assertNotEqual(absent.returncode, 0)
        self.assertIn("missing complete EnumerationMapping", absent.stdout)
        alias = self.audit(body.replace("@[legal_model] def binding : LegalModel (List Nat) :=",
            '@[legal_auxiliary "type alias"] abbrev Values := List Nat\n@[legal_model] def binding : LegalModel Values :=') + "end Probe")
        self.assertNotEqual(alias.returncode, 0)
        self.assertIn("missing complete EnumerationMapping", alias.stdout)
        wrong = self.audit(body + mapping.replace('"two"', '"three"') + "end Probe")
        self.assertNotEqual(wrong.returncode, 0)
        self.assertIn("canonical terms missing from model quotation", wrong.stdout)
        # The Lean kernel rejects a partial table before the architecture audit.
        with self.assertRaises(subprocess.CalledProcessError):
            self.audit(body + mapping.replace(', ("two", [2])', '') + "end Probe")
        with self.assertRaises(subprocess.CalledProcessError):
            self.audit(body + mapping.replace('("two", [2])', '("two", [1])') + "end Probe")
        with self.assertRaises(subprocess.CalledProcessError):
            self.audit(body.replace("[1, 2]", "[1, 1]") + mapping.replace('("two", [2])', '("two", [1])') + "end Probe")
        wrong_model = body + """
@[legal_model] def secondBinding : LegalModel (List Nat) :=
  ⟨binding.reading, [1, 2]⟩
"""
        wrong = self.audit(wrong_model + mapping + "end Probe")
        self.assertNotEqual(wrong.returncode, 0)
        self.assertIn("Probe.secondBinding: missing complete EnumerationMapping", wrong.stdout)

    def test_mapping_support_must_be_same_law_and_edition(self):
        body = """
@[legal_model] def binding : LegalModel (List Nat) :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "heading"⟩
     methods := [.literal]
     conclusion := "The item is in a supporting paragraph"
     scopeNote := "Synthetic scope"
     supporting := [⟨⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "2"⟩,
       "one"⟩, .relatedProvision, "item paragraph"⟩] }, [1]⟩
@[legal_model] def mapping : LegalModel.EnumerationMapping binding :=
  { entries := [("one", [1])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }
"""
        good = self.audit(body)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        bad = self.audit(body.replace('"2020-01-01", ⟨1,0⟩, "2"', '"2019-01-01", ⟨1,0⟩, "2"'))
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("canonical terms missing", bad.stdout)

    def test_inductive_constructors_require_source_bound_slices(self):
        body = """
namespace Probe
@[legal_model, legal_non_action] inductive Office where | first | second | outside
  deriving DecidableEq
@[legal_model] def binding : LegalModel (List Office) :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "first and second"⟩
     methods := [.literal]
     conclusion := "Two enumerated offices"
     scopeNote := "Synthetic scope" }, [.first,.second]⟩
@[legal_model] def mapping : LegalModel.EnumerationMapping binding :=
  { entries := [("first", [.first]), ("second", [.second])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }
"""
        outside = 'attribute [legal_auxiliary "outside the statutory list"] Office.outside\n'
        good = self.audit(body + outside + "end Probe")
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        bad = self.audit(body + "end Probe")
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("Office.outside: missing source-bound enumeration constructor mapping", bad.stdout)
        bad = self.audit(body.replace(" | outside", " | outside | fourth") + outside + "end Probe")
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("Office.fourth: missing source-bound enumeration constructor mapping", bad.stdout)
        bad = self.audit(body + outside + 'attribute [legal_auxiliary "not statutory"] Office.first\nend Probe')
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("Office.first: mapped statutory constructor cannot be auxiliary", bad.stdout)

    def test_action_roles_require_interpretation_bound_shared_adapter(self):
        body = """
@[legal_model, legal_action] inductive Verb where | decide | approve deriving DecidableEq
@[legal_model] def binding : LegalModel (List Verb) :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "decide and approve"⟩
     methods := [.literal], conclusion := "Two distinct actions", scopeNote := "Synthetic scope" }, [.decide,.approve]⟩
@[legal_model] def mapping : LegalModel.EnumerationMapping binding :=
  { entries := [("decide", [.decide]), ("approve", [.approve])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }
"""
        adapter = """
@[legal_model] def concepts : LegalModel (Verb → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨binding.reading, fun | .decide => [.decide] | .approve => [.approve]⟩
"""
        good = self.audit(body + adapter)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        missing = self.audit(body)
        self.assertNotEqual(missing.returncode, 0)
        self.assertIn("missing unique source-bound Shared action adapter", missing.stdout)
        empty = self.audit(body + adapter.replace("| .approve => [.approve]", "| .approve => []"))
        self.assertNotEqual(empty.returncode, 0)
        self.assertIn("unmapped shared action value", empty.stdout)
        wrong_law_adapter = adapter.replace("binding.reading,", """{ binding.reading with
    source := ⟨⟨.pending "other" "Other law", "2030-01-01", ⟨2,0⟩, "1"⟩, "unrelated"⟩ },""")
        wrong_law = self.audit(body + wrong_law_adapter)
        self.assertNotEqual(wrong_law.returncode, 0)
        self.assertIn("lacks exact source", wrong_law.stdout)
        wrong_version_adapter = adapter.replace("binding.reading,", """{ binding.reading with
    source := { binding.reading.source with
      provision := { binding.reading.source.provision with edition := "2030-01-01" } } },""")
        wrong_version = self.audit(body + wrong_version_adapter)
        self.assertNotEqual(wrong_version.returncode, 0)
        self.assertIn("lacks exact source", wrong_version.stdout)
        with_history = wrong_version_adapter.replace('edition := "2030-01-01" } } },',
          'edition := "2030-01-01" } }, supporting := [⟨binding.reading.source, .historicalText, "retained action"⟩] },')
        good_history = self.audit(body + with_history)
        self.assertEqual(good_history.returncode, 0, good_history.stdout + good_history.stderr)
        unclassified = self.audit(body.replace(", legal_action", ""))
        self.assertNotEqual(unclassified.returncode, 0)
        self.assertIn("choose exactly one legal_action or legal_non_action", unclassified.stdout)

    def test_nested_enum_pair_mapping_must_preserve_association(self):
        body = """
@[legal_model, legal_non_action] inductive Seat where | chair | deputy deriving DecidableEq
@[legal_model, legal_non_action] inductive Count where | one | several deriving DecidableEq
@[legal_model] def binding : LegalModel (List (Seat × Count)) :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "chair and deputies"⟩
     methods := [.literal], conclusion := "paired values", scopeNote := "synthetic" }, [(.chair,.one),(.deputy,.several)]⟩
@[legal_model] def mapping : LegalModel.EnumerationMapping binding :=
  { entries := [("chair", [(.chair,.one)]), ("deputies", [(.deputy,.several)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }
"""
        good = self.audit(body)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        bad = self.audit(body.replace("| several deriving", "| several | unknown deriving"))
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("Count.unknown: missing source-bound enumeration constructor mapping", bad.stdout)
        with self.assertRaises(subprocess.CalledProcessError):
            self.audit(body.replace('("chair", [(.chair,.one)]), ("deputies", [(.deputy,.several)])',
                                    '("chair", [(.chair,.several)]), ("deputies", [(.deputy,.one)])'))

    def test_payload_constructor_heads_require_explicit_slice(self):
        body = """
@[legal_model, legal_non_action] inductive Office where | appointed (level : Nat) | elected
  deriving DecidableEq
@[legal_model] def binding : LegalModel (List Office) :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "appointed and elected"⟩
     methods := [.literal], conclusion := "two cases", scopeNote := "synthetic" }, [.appointed 1,.elected]⟩
@[legal_model] def mapping : LegalModel.EnumerationMapping binding :=
  { entries := [("appointed", [.appointed 1]), ("elected", [.elected])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }
"""
        good = self.audit(body)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        bad = self.audit(body.replace("| elected", "| elected | removed (level : Nat)"))
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("Office.removed: missing source-bound enumeration constructor mapping", bad.stdout)

    def test_discovery_recognizes_aliased_model_and_mapping(self):
        body = """
@[legal_auxiliary "type alias"] abbrev Values := List Nat
@[legal_auxiliary "model alias"] abbrev Model := LegalModel Values
@[legal_model] def binding : Model :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "one"⟩
     methods := [.literal]
     conclusion := "One value"
     scopeNote := "Synthetic scope" }, [1]⟩
@[legal_auxiliary "inner type alias"] abbrev MyNat := Nat
@[legal_model] def innerAlias : LegalModel (List MyNat) := ⟨binding.reading, binding.expected⟩
@[legal_auxiliary "mapping alias"] abbrev Mapping := LegalModel.EnumerationMapping binding
@[legal_model] def mapping : Mapping :=
  { entries := [("one", [1])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }
"""
        result = self.audit(body, discover=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        import json
        rows = [json.loads(line) for line in result.stdout.splitlines()]
        row = next(row for row in rows if row["declaration"] == "binding" and row["kind"] == "scope")
        self.assertEqual(row["enumerationMappings"], ["mapping"])
        alias = next(r for r in rows if r["declaration"] == "innerAlias" and r["kind"] == "scope")
        self.assertEqual(alias["meaningType"], row["meaningType"])

    def test_review_projection_has_distinct_classification_and_still_bound(self):
        body = """
@[legal_model] def binding : LegalModel (List Nat) :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "one"⟩
     methods := [.literal], conclusion := "one", scopeNote := "synthetic" }, [1]⟩
@[legal_model] def mapping : LegalModel.EnumerationMapping binding :=
  { entries := [("one", [1])], termsPresent := by decide, distinctTerms := by decide
    distinctValues := by decide, complete := by decide }
@[norm_projection]
def projection : LegalModel.EnumerationProjection binding :=
  { relation := .authority, paragraphRelations := [.authority], actor := "actor", prerequisites := []
    decode := fun _ => some [1] }
"""
        good = self.audit(body)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        discovered = self.audit(body, discover=True)
        self.assertEqual(discovered.returncode, 0, discovered.stdout + discovered.stderr)
        import json
        rows = [json.loads(line) for line in discovered.stdout.splitlines()]
        row = next(row for row in rows if row["declaration"] == "binding" and row["kind"] == "scope")
        self.assertEqual(row["enumerationProjections"], ["projection"])
        wrong = self.audit(body.replace('@[norm_projection]', '@[legal_model]'))
        self.assertNotEqual(wrong.returncode, 0)
        self.assertIn("review projection must use norm_projection, not legal_model", wrong.stdout)
        wrong_aux = self.audit(body.replace('@[norm_projection]', '@[legal_auxiliary "not a legal rule"]'))
        self.assertNotEqual(wrong_aux.returncode, 0)
        self.assertIn("incompatible classification", wrong_aux.stdout)
        alias = body.replace('@[norm_projection]\ndef projection : LegalModel.EnumerationProjection binding',
                             '@[legal_auxiliary "abbreviation only"] abbrev ProjectionAlias := LegalModel.EnumerationProjection binding\n@[norm_projection]\ndef projection : ProjectionAlias')
        valid_alias = self.audit(alias)
        self.assertEqual(valid_alias.returncode, 0, valid_alias.stdout + valid_alias.stderr)
        wrong_alias = self.audit(alias.replace('@[norm_projection]', '@[legal_auxiliary "wrong marker"]'))
        self.assertNotEqual(wrong_alias.returncode, 0)
        self.assertIn("incompatible classification", wrong_alias.stdout)
        # A reference occurring only in an auxiliary mutation cannot satisfy
        # the legal-model source association requirement.
        smuggled = body.replace('@[norm_projection]', '@[legal_model] def syntheticOnly : Nat := 123\n@[norm_projection]')
        smuggled = smuggled.replace('decode := fun _ => some [1] }',
            'decode := fun _ => some [1]\n    variants := [(fun s => if syntheticOnly == 123 then s else "wrong", some true)] }')
        rejected = self.audit(smuggled)
        self.assertNotEqual(rejected.returncode, 0)
        self.assertIn("syntheticOnly: no complete LegalModel association", rejected.stdout)
        discovery = self.audit(smuggled, discover=True)
        self.assertEqual(discovery.returncode, 0, discovery.stdout + discovery.stderr)
        rows = [json.loads(line) for line in discovery.stdout.splitlines()]
        row = next(row for row in rows if row["declaration"] == "binding" and row["kind"] == "scope")
        self.assertNotIn("syntheticOnly", row["coveredModels"])


    def test_projection_equivalence_requires_real_mutation(self):
        source = """
import CnLawNormVerify.Adapter
open CnLaw CnLawNormVerify
def model : LegalModel (List Nat) :=
  ⟨{ source := ⟨⟨.registered "fixture", "2020-01-01", ⟨1,0⟩, "1"⟩, "one and two"⟩
     methods := [.literal], conclusion := "synthetic", scopeNote := "synthetic" }, [1,2]⟩
def probeSec : Sec :=
  { id := "fixture1", lawId := "fixture", articleNo := 1, status := .inForce, subs := [("1",.inForce)] }
def probeItem : Item :=
  { loc := ⟨probeSec, "1", some 0⟩
    rules := [{ kind := .power, who := "actor", what := "one and two", quote := "one and two" }] }
def probeSnapshot : Snapshot := ⟨"fixture", "2020-01-01", [probeItem]⟩
def projection : LegalModel.EnumerationProjection model :=
  { relation := .authority, paragraphRelations := [.authority], actor := "actor", prerequisites := []
    decode := fun s => if s == "one and two" then some [1,2] else if s == "two and one" then some [2,1] else none
    variants := [(fun s => s.replace "one and two" "two and one", some true)] }
#guard (enumerationProjectionRegressions model projection probeSnapshot).all id
#guard !(enumerationProjectionRegressions model {projection with variants := [(id, some true)]} probeSnapshot).all id
def wrongQuoteSnapshot : Snapshot :=
  { probeSnapshot with items := [{probeItem with rules := probeItem.rules.map (fun r => {r with quote := "wrong quote"})}] }
#guard !(enumerationProjectionRegressions model projection wrongQuoteSnapshot).all id
-- Generic synthetic relationship case: changing pair alignment preserves both
-- marginal sets, but actual changed Norm expression disagrees with the paired model.
def pairModel : LegalModel (List (Nat × Nat)) := ⟨model.reading, [(1,1),(2,2)]⟩
def pairProjection : LegalModel.EnumerationProjection pairModel :=
  { relation := .authority, paragraphRelations := [.authority], actor := "actor", prerequisites := []
    decode := fun s => if s == "one and two" then some [(1,1),(2,2)]
      else if s == "swapped attributes" then some [(1,2),(2,1)] else none
    variants := [(fun _ => "swapped attributes", some false)] }
#guard (enumerationProjectionRegressions pairModel pairProjection probeSnapshot).all id
#guard decide (([(1,1),(2,2)] : List (Nat × Nat)).map Prod.fst |>.Perm ([(1,2),(2,1)].map Prod.fst))
#guard decide (([(1,1),(2,2)] : List (Nat × Nat)).map Prod.snd |>.Perm ([(1,2),(2,1)].map Prod.snd))

"""
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "Projection.lean"
            file.write_text(source, encoding="utf-8")
            result = subprocess.run(["lake", "env", "lean", str(file)], cwd=ROOT,
                                    capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_theorem_statement_must_trace_to_model_or_auxiliary_reason(self):
        orphan = self.audit("theorem orphan : (1 : Nat) = 1 := rfl")
        self.assertNotEqual(orphan.returncode, 0)
        self.assertIn("theorem statement has no bound legal model", orphan.stdout)
        good = self.audit('@[legal_auxiliary "pure arithmetic lemma"] theorem helper : (1 : Nat) = 1 := rfl')
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        model = self.audit("""
@[legal_model] def threshold : Nat := 3
@[legal_model] def binding : LegalModel Nat :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "Synthetic text"⟩
     methods := [.literal]
     conclusion := "Synthetic threshold"
     scopeNote := "Synthetic scope" }, threshold⟩
theorem boundProperty : threshold = 3 := rfl
""")
        self.assertEqual(model.returncode, 0, model.stdout + model.stderr)
        source_only = self.audit("""
@[legal_source] def source : LawSource.SourceText :=
  ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "one"⟩
@[legal_model] def binding : LegalModel Nat :=
  ⟨{ source := source, methods := [.literal], conclusion := "one", scopeNote := "fixture" }, 1⟩
theorem notModel : source.quotation = "one" := rfl
""")
        self.assertNotEqual(source_only.returncode, 0)
        self.assertIn("theorem statement has no bound legal model", source_only.stdout)

    def test_incomplete_source(self):
        result = self.audit('''
@[legal_source] def badSource : LawSource.SourceText :=
  ⟨⟨.pending "fixture" "Fixture only", "", ⟨1,0⟩, "1"⟩, "Synthetic text"⟩
''')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("incomplete source anchor", result.stdout)


if __name__ == "__main__":
    unittest.main()
