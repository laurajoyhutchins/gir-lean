"""Exercise binding without running the entire qualification scheduler."""
import hashlib
import sqlite3
import tempfile
import unittest
from contextlib import closing
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import Mock, patch

from test_declaration_store import legacy_ingest
from lean_verification.catalog_analysis import compare, dependency_identities, snapshot
from lean_verification.catalog_binding import observe_replay_catalog
from lean_verification.declaration_store import encode, encoded_row, ingest, snapshot_digest, StoredExpression, COMPILER_FIELDS, COMPILER_FLAGS
from lean_verification.replay_cache import digest, file_hash


def row(name, refs=()):
    dag = {"universeArity": 0, "root": 0, "nodes": [["nat", 1]]}
    return dict(name=name, module="M.N", kind="definition", type="Nat",
                privateName=False, references=list(refs), typeExpr=dag, valueExpr=dag,
                kernelMetadata={"name": ["str", ["anonymous"], name], "universeArity": 0,
                                "reducibility": "[semireducible]", "safety": "safe",
                                "hints": ["regular", 1], "all": [["str", ["anonymous"], name]]},
                ruleExprs=[], compilerMetadata={f: False if f in COMPILER_FLAGS else None
                                               for f in COMPILER_FIELDS})


class CatalogBindingTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.out = self.root / "isolated"
        self.obj = self.out / "M/N.olean"
        self.obj.parent.mkdir(parents=True)
        self.obj.write_bytes(b"object")
        self.module_key, self.prepared, self.external, self.axiom = [digest(i) for i in range(4)]
        self.external_node = digest(["external-root", "Ext", self.external])
        self.obligations = SimpleNamespace(
            objects={"M.N": {"N.olean": file_hash(self.obj)}},
            keys={"M.N": self.module_key}, result_keys={"transitive-axioms": self.axiom})
        self.trace = SimpleNamespace(checked=[
            dict(key=k, kind=kind, name=name) for k, kind, name in [
                (self.module_key, "module", "M.N"),
                (self.prepared, "preparation", "external-preparation"),
                (self.external_node, "external-root", "Ext"),
                (self.axiom, "obligation", "transitive-axioms")]])
        self.preparation = SimpleNamespace(
            result={"identity_mode": "module-closure"}, validate_current=Mock())
        self.rows = [row("A", ["Ext.x"]), row("B", ["A"]), row("Independent")]
        self.ir_records = [
            {"recordKind": "ir-symbol", "module": "M.N", "observation": {
                "symbol": {"name": ["str", ["anonymous"], "A"], "display": "A"},
                "payload": ["function", [], ["tobject"], [["ret", ["erased"]]], 0, 0, None], "calls": []}},
            {"recordKind": "ir-module", "module": "M.N", "symbolCount": 1, "isModule": False}]
        self.scope = {"recordKind": "expression-scope", "intrinsicModules": ["M.N"], "reusedModules": []}
        self.records = self.rows + [self.scope] + self.ir_records
        self.env = {"LEAN_PATH": str(self.out)}

    def capture(self, compilation_key=None, **options):
        return observe_replay_catalog(
            self.root, self.out, ["M.N"], self.env,
            obligations=self.obligations, trace=self.trace, preparation=self.preparation,
            prepared=self.prepared, external_key={"Ext": self.external},
            external_nodes={"Ext": self.external_node}, compilation_key=compilation_key, **options)

    def observe(self, compilation_key=None):
        captured = self.capture(compilation_key)
        return captured.rows, captured.binding

    def test_capture_and_object_changes(self):
        with patch("lean_verification.inspection.collect", return_value=self.records) as collect:
            rows, binding = self.observe()
            collect.assert_called_once_with(self.root, ["M.N"], "catalog", env=self.env, identities=True, lowered_ir=True, observe_origins=True)
            self.assertEqual(self.preparation.validate_current.call_count, 2)
            self.assertEqual(rows, self.rows)
            self.assertEqual(binding["local_objects_sha256"], digest({"M/N.olean": file_hash(self.obj)}))
            self.assertEqual(binding["axiom_obligation"], self.axiom)
            self.assertEqual(binding["external_root_keys"], {"Ext": self.external})
            self.assertEqual(binding["method"], "source-replay")
            ir = binding["lowered_ir"]["modules"]["M.N"]
            self.assertEqual(ir["artifacts"], {"M/N.olean": file_hash(self.obj)})
            self.assertEqual(ir["symbols"][0]["declaration"], "A")
            key = digest("compilation")
            self.trace.checked.append(dict(key=key, kind="obligation", name="lake-compilation"))
            _, cold = self.observe(key)
            self.assertEqual(cold["compilation_key"], key)
            self.assertEqual(cold["method"], "lake-compilation")
        def mutate(*args, **kwargs):
            self.obj.write_bytes(b"changed")
            return self.records
        with patch("lean_verification.inspection.collect", side_effect=mutate):
            with self.assertRaisesRegex(RuntimeError, "during catalog inspection"):
                self.observe()
        with patch("lean_verification.inspection.collect") as collect:
            with self.assertRaisesRegex(RuntimeError, "before catalog inspection"):
                self.observe()
            collect.assert_not_called()

    def test_exact_and_partial_catalog_reuse(self):
        path = self.root / "catalog.sqlite"
        with patch("lean_verification.inspection.collect", return_value=self.records):
            first = self.capture()
            key = first.publish(path, ["M.N"], source_key="s", tool_key="t")
        self.assertEqual(key, hashlib.sha256(encode(["s", "t", ["M.N"], first.rows,
                                                    first.binding]).encode()).hexdigest())
        self.assertEqual(snapshot_digest("s", "t", ["M.N"], iter(first.rows), first.binding), key)
        with patch("lean_verification.inspection.collect") as collect:
            reused = self.capture(reuse_at=path, source_key="s", tool_key="t")
            collect.assert_not_called()
            self.assertEqual(reused.metrics["mode"], "snapshot-reuse")
            self.assertEqual(reused.publish(path, ["M.N"], source_key="s", tool_key="t"), key)
            self.assertEqual(reused.metrics["database_growth_bytes"], 0)
        # Even an identical module receipt must not reuse contextual compiler metadata.
        new_rows = [dict(r) for r in self.rows]
        new_rows[0]["compilerMetadata"] = dict(new_rows[0]["compilerMetadata"], inline="inline")
        partial_rows = [dict({k: v for k, v in r.items()
                              if k not in {"typeExpr", "valueExpr", "ruleExprs", "references"}},
                             hasValue=r["valueExpr"] is not None) for r in new_rows]
        partial_scope = dict(self.scope, reusedModules=["M.N"])
        with patch("lean_verification.inspection.collect", return_value=partial_rows + [partial_scope]) as collect:
            partial = self.capture(reuse_at=path, source_key="edited", tool_key="t")
            collect.assert_called_once_with(self.root, ["M.N"], "catalog", env=self.env,
                                            identities=True, lowered_ir=True, observe_origins=True,
                                            ir_modules=[], expression_modules=["M.N"])
            self.assertEqual(partial.metrics["mode"], "partial-expression-reuse")
            self.assertEqual(partial.metrics["expression_declarations_reused"], 3)
            self.assertEqual(["".join(encoded_row(r)) for r in partial.rows],
                             [encode(r) for r in new_rows])
            self.assertTrue(all(isinstance(r["typeExpr"], StoredExpression) for r in partial.rows))
            self.assertIs(partial.rows[0]["typeExpr"], partial.rows[1]["valueExpr"])
            second = partial.publish(path, ["M.N"], source_key="edited", tool_key="t")
            self.assertEqual(second, snapshot_digest("edited", "t", ["M.N"], new_rows, partial.binding))
            self.assertEqual(partial.rows[0]["compilerMetadata"]["inline"], "inline")
            self.assertEqual(partial.binding["lowered_ir"], first.binding["lowered_ir"])
        with patch("lean_verification.inspection.collect", return_value=new_rows + [dict(self.scope, intrinsicModules=[])]) as collect:
            ambiguous = self.capture(reuse_at=path, source_key="ambiguous", tool_key="t")
            self.assertEqual(ambiguous.metrics["mode"], "partial-ir-reuse")
            self.assertEqual(ambiguous.rows, new_rows)
            self.assertEqual(ambiguous.binding["expression_modules"], [])
        with patch("lean_verification.inspection.collect", return_value=partial_rows[:-1] + [partial_scope]):
            with self.assertRaisesRegex(ValueError, "Incomplete reused declaration coverage"):
                self.capture(reuse_at=path, source_key="incomplete", tool_key="t")
        with patch("lean_verification.inspection.collect", return_value=self.records) as collect:
            other_tool = self.capture(reuse_at=path, source_key="s", tool_key="other")
            collect.assert_called_once()
            self.assertEqual(other_tool.metrics["mode"], "fresh")
        with closing(sqlite3.connect(path)) as db, db:
            db.execute("UPDATE declaration_record SET type='changed' WHERE name='A'")
        with patch("lean_verification.inspection.collect") as collect:
            with self.assertRaisesRegex(ValueError, "identity mismatch"):
                self.capture(reuse_at=path, source_key="s", tool_key="t")
            collect.assert_not_called()

    def test_stored_dags_are_verified_once_without_decoding(self):
        from lean_verification import catalog_reuse
        from lean_verification.declaration_store import encode, intern_expression
        import json
        # Include escaping, a non-ASCII name, and a recursor RHS to exercise
        # every location in which a raw canonical DAG enters a row.
        dag = {"universeArity": 0, "root": 0, "nodes": [["str", 'a"\\é']]}
        rec = row("R")
        rec.update(kind="recursor", typeExpr=dag, valueExpr=None, ruleExprs=[dag])
        rec["kernelMetadata"] = dict(name=["str", ["anonymous"], "R"], universeArity=0,
            reducibility="[semireducible]", all=[], numParams=0, numIndices=0,
            numMotives=1, numMinors=1, k=False, isUnsafe=False,
            rules=[{"ctor": ["str", ["anonymous"], "Ctor"], "nfields": 0}])
        path = self.root / "catalog.sqlite"
        with patch("lean_verification.inspection.collect", return_value=self.records + [rec]):
            first = self.capture()
            key = first.publish(path, ["M.N"], source_key="s", tool_key="t")
        real_loads = json.loads
        def no_dag_decode(text, *args, **kwargs):
            self.assertFalse(isinstance(text, str) and text.startswith('{"nodes":['))
            return real_loads(text, *args, **kwargs)
        with closing(sqlite3.connect(path)) as db:
            db.execute("BEGIN")
            verified, payloads = {}, {}
            with patch.object(catalog_reuse, "check_expression_identity", wraps=catalog_reuse.check_expression_identity) as check, \
                 patch.object(catalog_reuse.json, "loads", side_effect=no_dag_decode):
                cached = catalog_reuse.verify_snapshot(db, key, "s", "t", ["M.N"], first.binding,
                    retain=["M.N"], verified=verified, payloads=payloads)
                catalog_reuse.verify_snapshot(db, key, "s", "t", ["M.N"], first.binding,
                                              verified=verified)
                self.assertEqual(check.call_count, 2)
            stored = cached["M.N"]["R"]
            self.assertIs(stored["typeExpr"], stored["ruleExprs"][0])
            self.assertEqual("".join(encoded_row(stored)), encode(rec))
            self.assertEqual(len(payloads), 2)
            # The existing expression ID must point to the exact stored bytes.
            db.rollback()
        with closing(sqlite3.connect(path)) as db, db:
            db.execute("UPDATE expression SET dag=? WHERE id=?",
                       (encode(dict(dag, nodes=[["nat", 9]])), stored["typeExpr"].identity))
            with self.assertRaisesRegex(ValueError, "identity collision"):
                intern_expression(db, stored["typeExpr"])
        with closing(sqlite3.connect(path)) as db:
            with self.assertRaisesRegex(ValueError, "Stored expression identity mismatch"):
                catalog_reuse.verify_snapshot(db, key, "s", "t", ["M.N"], first.binding)

    def test_expression_provenance_requires_complete_object_identity(self):
        from lean_verification.catalog_reuse import matching_expressions
        with patch("lean_verification.inspection.collect", return_value=self.records):
            binding = self.capture().binding
        context = dict(binding)
        self.assertEqual(matching_expressions(binding, context, {"M.N"}), {"M.N"})
        context["module_object_keys"] = {"M.N": digest("different private object")}
        self.assertEqual(matching_expressions(binding, context, {"M.N"}), set())
        context = dict(binding, module_keys={"M.N": digest("different receipt")})
        self.assertEqual(matching_expressions(binding, context, {"M.N"}), set())
        self.assertEqual(matching_expressions(dict(binding, expression_modules=[]), binding, {"M.N"}), set())
        legacy = {k: v for k, v in binding.items() if k not in {"module_object_keys", "expression_modules"}}
        self.assertEqual(matching_expressions(legacy, binding, {"M.N"}), set())

    def test_missing_trace_and_partial_catalog(self):
        self.trace.checked.pop()
        with patch("lean_verification.inspection.collect") as collect:
            with self.assertRaisesRegex(ValueError, "prerequisites"):
                self.observe()
            collect.assert_not_called()
        self.trace.checked.append(dict(key=self.axiom, kind="obligation", name="transitive-axioms"))
        incomplete = dict(row("A"))
        del incomplete["typeExpr"], incomplete["valueExpr"], incomplete["kernelMetadata"], incomplete["ruleExprs"], incomplete["compilerMetadata"]
        with patch("lean_verification.inspection.collect", return_value=[incomplete, self.scope]):
            with self.assertRaisesRegex(ValueError, "expression types"):
                self.observe()
        partial = dict(row("A"))
        del partial["compilerMetadata"]
        with patch("lean_verification.inspection.collect", return_value=[partial, self.scope]):
            with self.assertRaisesRegex(ValueError, "selected compiler metadata"):
                self.observe()
        with patch("lean_verification.inspection.collect", return_value=self.rows + [self.scope]):
            with self.assertRaisesRegex(ValueError, "Incomplete lowered IR module coverage"):
                self.observe()
        with patch("lean_verification.inspection.collect", return_value=self.records):
            self.preparation.validate_current.side_effect = [None, RuntimeError("external changed")]
            with self.assertRaisesRegex(RuntimeError, "external changed"):
                self.observe()

    def test_binding_migration_and_external_propagation(self):
        path = self.root / "catalog.sqlite"
        def save(binding=None, rows=None):
            return ingest(path, ["M.N"], self.rows if rows is None else rows,
                          source_key="s", tool_key="t", binding=binding)
        legacy_rows = [{k: v for k, v in row.items() if k not in {"kernelMetadata", "ruleExprs", "compilerMetadata"}}
                       for row in self.rows]
        legacy = legacy_ingest(path, 2, ["M.N"], legacy_rows, source_key="s", tool_key="t")
        with closing(sqlite3.connect(path)) as db:
            self.assertIsNone(snapshot(db, legacy)["replay_binding"])
        with patch("lean_verification.inspection.collect", return_value=self.records):
            _, binding = self.observe()
        first = save(binding)
        self.assertEqual(save(rows=legacy_rows), legacy)
        self.assertEqual(save(binding), first)
        self.assertNotEqual(first, legacy)
        second = save(dict(binding, external_preparation=digest("changed")))
        third = save(dict(binding, local_objects_sha256=digest("changed")))
        with closing(sqlite3.connect(path)) as db:
            self.assertEqual(db.execute("PRAGMA user_version").fetchone(), (5,))
            self.assertEqual(db.execute("PRAGMA foreign_key_check").fetchall(), [])
            self.assertIsNone(snapshot(db, legacy)["replay_binding"])
            self.assertEqual(dependency_identities(db, legacy)["declarations"]["Independent"]["coverage_gaps"],
                             ["missing_compiler_metadata", "missing_kernel_metadata"])
            self.assertEqual(snapshot(db, first)["replay_binding"], binding)
            a = dependency_identities(db, first)
            self.assertEqual(a["declarations"]["B"]["coverage_gaps"], ["external_module_context_only"])
            self.assertFalse(a["qualification_evidence"])
            self.assertEqual(compare(db, first, second)["observed_dependency_identity_changes"], ["A", "B"])
            self.assertEqual(compare(db, first, third)["observed_dependency_identity_changes"], [])
        with self.assertRaisesRegex(ValueError, "Malformed replay catalog binding"):
            save(dict(binding, module_keys={}))


    def test_migrate_v4_bound_snapshot_preserves_hash_and_observations(self):
        from lean_verification.catalog_reuse import verify_snapshot
        path = self.root / "legacy.sqlite"
        with patch("lean_verification.inspection.collect", return_value=self.records):
            captured = self.capture()
        legacy = legacy_ingest(path, 4, ["M.N"], captured.rows, source_key="s", tool_key="t", binding=captured.binding)
        with closing(sqlite3.connect(path)) as db:
            before = dependency_identities(db, legacy)
            verify_snapshot(db, legacy, "s", "t", ["M.N"], captured.binding)
        self.assertEqual(captured.publish(path, ["M.N"], source_key="s", tool_key="t"), legacy)
        with closing(sqlite3.connect(path)) as db:
            self.assertEqual(db.execute("PRAGMA user_version").fetchone(), (5,))
            self.assertEqual(db.execute("PRAGMA foreign_key_check").fetchall(), [])
            self.assertEqual(dependency_identities(db, legacy), before)
            verify_snapshot(db, legacy, "s", "t", ["M.N"], captured.binding)
        with patch("lean_verification.inspection.collect") as collect:
            reused = self.capture(reuse_at=path, source_key="s", tool_key="t")
            collect.assert_not_called()
            self.assertEqual(reused.publish(path, ["M.N"], source_key="s", tool_key="t"), legacy)

    def test_migrate_bound_snapshot_without_metadata(self):
        path = self.root / "catalog.sqlite"
        with patch("lean_verification.inspection.collect", return_value=self.records):
            _, binding = self.observe()
        legacy_rows = [{k: v for k, v in row.items() if k not in {"kernelMetadata", "ruleExprs", "compilerMetadata"}}
                       for row in self.rows]
        old_binding = {k: v for k, v in binding.items() if k not in {"lowered_ir", "module_object_keys", "expression_modules"}}
        def save(rows, observed):
            return ingest(path, ["M.N"], rows, source_key="s", tool_key="t", binding=observed)
        legacy = legacy_ingest(path, 3, ["M.N"], legacy_rows, source_key="s", tool_key="t", binding=old_binding)
        fresh = save(self.rows, binding)
        self.assertNotEqual(fresh, legacy)
        self.assertEqual(save(legacy_rows, old_binding), legacy)
        with closing(sqlite3.connect(path)) as db:
            self.assertEqual(snapshot(db, legacy)["replay_binding"], old_binding)
            self.assertEqual(db.execute("SELECT count(*) FROM declaration_metadata WHERE snapshot=?", (legacy,)).fetchone(), (0,))
            self.assertEqual(db.execute("SELECT count(*) FROM declaration_metadata WHERE snapshot=?", (fresh,)).fetchone(), (3,))
            self.assertEqual(compare(db, legacy, fresh)["changed"],
                             {r["name"]: ["kernel_metadata_coverage", "compiler_metadata_coverage"] for r in self.rows})
            self.assertEqual(db.execute("PRAGMA foreign_key_check").fetchall(), [])

if __name__ == "__main__":
    unittest.main()
