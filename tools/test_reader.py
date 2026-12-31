"""Regression checks for the passage join. Run after npm run records --prefix web."""
import json
import subprocess
import unittest
from unittest.mock import patch

import reader


class ReaderTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = reader.load(reader.CONTENT / "joined.json")
        cls.decls = reader.declarations()

    def test_abstract_and_coverage(self):
        funnel = reader.paper("funnel")
        original = reader.paper("original")
        self.assertEqual(set(self.data["records"]), {i for i,p in funnel.items() if p["kind"] != "ref"})
        self.assertEqual(set(self.data["original"]), {i for i,p in original.items() if p["kind"] != "ref"})
        for key, record in self.data["records"].items():
            with self.subTest(passage=key):
                linked = [point["lean"]["name"] for point in record["note"]["points"] if "lean" in point]
                self.assertTrue(linked)
                self.assertLessEqual(set(linked), {item["name"] for item in record["lean"]})

    def test_shared_declarations_keep_the_local_comparison(self):
        for key, record in self.data["records"].items():
            first = {}
            for point in record["note"]["points"]:
                if "lean" in point:
                    first.setdefault(point["lean"]["name"], point)
            entries = {item["name"]: item for item in record["lean"]}
            for name, point in first.items():
                with self.subTest(passage=key, declaration=name):
                    self.assertEqual(entries[name]["title"], point["lead"])
                    for field in ("says", "differs"):
                        self.assertEqual(entries[name][field], point["lean"][field])

    def test_graph_separates_explanations_from_proof_dependencies(self):
        graph = self.data["graph"]
        def targets(key):
            return {e["to"] for e in graph[key] if e["from"] == "5.5-5"}
        self.assertIn("8.1-14", targets("edges"))
        self.assertNotIn("8.1-14", targets("proofEdges"))
        theorem = next(n for n in graph["nodes"] if n["id"] == "1.1.1-4")
        self.assertIn("Product coordinates over $T_O$", theorem["title"])

    def test_named_statement_precedes_its_introduction(self):
        records = self.data["records"]
        self.assertEqual(records["5.3-14"]["originals"][0], "o5.3-8")
        self.assertEqual(records["7-6"]["originals"][0], "o7-4")

    def test_original_statements_and_proofs_use_the_matching_note_and_keep_other_quotes(self):
        errors = []
        with patch.object(reader, "declarations", return_value=self.decls):
            data = reader.join({}, {}, lambda file, line: (line, ""), errors)
        self.assertEqual(errors, [])
        for original, matching, earlier in (
            ("o5.2-2", "5.2-4", "5.2-3"),
            ("o8.1-6", "8.1-10", "8.1-6"),
            ("o8.1-8", "8.1-15", "8.1-12"),
        ):
            with self.subTest(original=original):
                self.assertEqual(data["original"][original], matching)
                for note in (matching, earlier):
                    row = data["records"][note]
                    self.assertIn(original, row["originals"])
                    self.assertTrue(any(p["originalQuotes"].get(original) for p in row["note"]["points"]))
        self.assertEqual(data["original"]["o2.3-2"], "2.3-1")

    def test_compactness_for_the_two_kinds_of_disks(self):
        for section in ("edges", "proofEdges"):
            pairs = {(e["from"], e["to"]) for e in self.data["graph"][section]}
            self.assertIn(("8-5", "1.2-6"), pairs)
            self.assertIn(("unstated:compactness", "7-6"), pairs)
            self.assertNotIn(("unstated:compactness", "1.2-6"), pairs)

    def test_source_includes_end_of_display(self):
        row = self.data["records"]["5.2-15"]
        self.assertEqual(row["sourceLines"]["o5.2-13"], [1897, 1907])

    def test_duplicate_keys(self):
        with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
            reader.unique([("p", {}), ("p", {})])

    def test_broken_inputs_prevent_a_join(self):
        # Mutate a fresh in-memory copy. In particular, the historical abstract
        # failure must report both the orphaned note and its missing counterpart.
        notes = reader.passage_notes()
        notes["0-2"] = notes.pop("abstract-2")
        note = notes["1.2-6"]
        note["points"][0]["lean"]["name"] = "Coulomb.Missing"
        note["points"][1]["lean"]["differs"] = " "
        note["symbols"][0]["id"] = "missing"
        note["uses"] = [{"id": "missing", "why": "No such target"}, {"id": "1-1", "why": " "}]
        note["points"][0]["originalWords"] = {"o404-1": "foreign quote"}
        errors = []
        with patch.object(reader, "passage_notes", return_value=notes), patch.object(reader, "declarations", return_value=self.decls):
            reader.join({}, {}, lambda file, line: (line, ""), errors)
        for problem in ("abstract-2: no explanatory note", "0-2: note without passage",
                        "unknown declaration Coulomb.Missing", "missing Lean comparison",
                        "invalid definition", "invalid graph connection to missing",
                        "no reason for graph connection to 1-1", "quote does not belong to o404-1"):
            with self.subTest(problem=problem):
                self.assertIn(problem, "\n".join(errors))

    def test_explanations_with_notation_keep_their_definitions(self):
        notes = reader.passage_notes()
        # The notes of these passages use notation. One loses the field, one its entries.
        absent, empty = [k for k, n in notes.items() if any("$" in p["text"] for p in n["points"])][:2]
        del notes[absent]["symbols"]
        notes[empty]["symbols"] = []
        errors = []
        with patch.object(reader, "passage_notes", return_value=notes), patch.object(reader, "declarations", return_value=self.decls):
            reader.join({}, {}, lambda file, line: (line, ""), errors)
        for key in (absent, empty):
            self.assertIn(f"{key}: no definitions for notation in the explanation", errors)

    def test_symbol_definitions_have_unique_destinations_and_bare_tex(self):
        notes = reader.passage_notes()
        notes["1.2-9"]["symbols"] = [
            {"symbol": "n", "id": "1.2-9", "meaning": "The number of clockwise fibre turns."},
            {"symbol": "n", "id": "7.1-5", "meaning": "The boundary winding of a disk."},
            {"symbol": "n", "id": "1.2-9", "meaning": "A second meaning the reader would hide."},
            {"symbol": "$k$", "id": "1.2-9", "meaning": "The winding of a strand."},
        ]
        errors = []
        with patch.object(reader, "passage_notes", return_value=notes), patch.object(reader, "declarations", return_value=self.decls):
            data = reader.join({}, {}, lambda file, line: (line, ""), errors)
        self.assertEqual([e for e in errors if e.startswith("1.2-9:")], [
            "1.2-9: duplicate definition of 'n' at 1.2-9",
            "1.2-9: definition symbol must omit dollar signs: '$k$'",
        ])
        symbols = data["records"]["1.2-9"]["note"]["symbols"]
        self.assertEqual([s["symbolHtml"] for s in symbols[:2]], ["$n$", "$n$"])

    def test_phrase_and_link_check_uses_both_editions(self):
        # Use a minimal bad record. The CLI should identify each independent failure.
        note = {"points": [{"words": "absent phrase 933", "lean": {"name": "Coulomb.MainTheorem"},
                            "text": '<a href="#/nonexistent">broken</a>',
                            "source": {"to": "https://example.invalid/absent"}}]}
        data = {"records": {"abstract-2": {"note": note}}, "original": {}, "graph": {}}
        result = subprocess.run(["node", "--experimental-strip-types", "scripts/check-passages.ts"],
                                cwd=reader.WEB, input=json.dumps(data), text=True, capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        for problem in ("invalid link #/nonexistent", "invalid link https://example.invalid/absent",
                        "phrase does not match abstract-2", "oabstract-1: no highlights"):
            self.assertIn(problem, result.stderr)

    def test_a_definition_is_distinct_from_a_stated_claim(self):
        module = "CoulombFloer/ReaderEarly.lean"
        for name, expected in (("IsMinuscule", "definition"), ("SpectralCurveCriterion", "stated")):
            self.assertEqual(reader.status_of("Coulomb." + name, module, "def", ": Prop :="), expected)
        self.assertEqual(reader.status_of("Coulomb.x", module, "theorem", "x : True := by trivial"), "proved")

    def test_a_result_that_assumes_the_main_theorem_says_so(self):
        for code, expected in (("/-- From `MainTheorem`. -/\ntheorem x (h : MainTheorem) (G : Q) : P := by\n  exact h", True),
                               ("theorem x (h : MainTheoremFor R η ħ G stop) : P := by", True),
                               ("/-- Used for `MainTheorem` (h : MainTheorem). -/\ntheorem x : P := by\n  trivial", False)):
            self.assertEqual(reader.assumes_main_theorem(code), expected)


if __name__ == "__main__":
    unittest.main()
