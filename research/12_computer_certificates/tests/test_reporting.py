"""Regression checks using temporary toy modules and exact binary endpoints."""
import ast
from decimal import Decimal
from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parents[1]
RUNNER = "run_all_certificates.py"


def load_reporting():
    spec = importlib.util.spec_from_file_location("test_target_reporting", HERE / "interval_reporting.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class ReportingTests(unittest.TestCase):
    def test_enclosures_round_outward_for_both_signs(self):
        reporting = load_reporting()
        for sign in (0, 1):
            mantissa = 2 ** 59 + 3
            pt = (sign, mantissa, -60, mantissa.bit_length())
            interval = type("BinaryInterval", (), {"_mpi_": (pt, pt)})()
            exact = Fraction((-1 if sign else 1) * mantissa, 2 ** 60)
            self.assertLessEqual(Fraction(Decimal(reporting.iv_lo_str(interval, 7))), exact)
            self.assertGreaterEqual(Fraction(Decimal(reporting.iv_hi_str(interval, 7))), exact)
            self.assertLessEqual(Fraction(reporting.iv_lo_float(interval)), exact)
            self.assertGreaterEqual(Fraction(reporting.iv_hi_float(interval)), exact)

    def test_nonfinite_refused(self):
        reporting = load_reporting()
        p = (0, 0, 0, -2)
        interval = type("Infinite", (), {"_mpi_": (p, p)})()
        with self.assertRaises(ValueError):
            reporting.iv_lo_str(interval)


class RunnerTests(unittest.TestCase):
    def setUp(self):
        self.scratch = tempfile.TemporaryDirectory()
        self.addCleanup(self.scratch.cleanup)
        root = Path(self.scratch.name)
        self.folder = root / "12_computer_certificates"
        self.folder.mkdir()
        shared = root / "00_shared_spec"
        shared.mkdir()
        (shared / "conventions.py").write_text("")
        shutil.copyfile(HERE / RUNNER, self.folder / RUNNER)
        source = ast.parse((self.folder / RUNNER).read_text())
        table = next(n.value for n in source.body if isinstance(n, ast.Assign)
                     and isinstance(n.targets[0], ast.Name) and n.targets[0].id == "MODULES")
        self.cases = ast.literal_eval(table)
        for cid in self.cases:
            self.fixture(cid)

    def fixture(self, cid, *, flag=True, omit=None, error=False):
        module, fn, identifier, sections = self.cases[cid]
        result = {s: {"example": 1} for s in sections}
        if "results" in result:
            result["results"] = {str(i): i for i in range(5)}
        result.update(certificate=identifier, checks_passed=flag)
        result.pop(omit, None)
        body = 'raise TypeError("fixture error")' if error else f"return {result!r}"
        (self.folder / (module + ".py")).write_text(f"def {fn}():\n    {body}\n")

    def execute(self, *args, optimize=False):
        cmd = [sys.executable]
        if optimize:
            cmd.append("-O")
        cmd.extend([str(self.folder / RUNNER), *args])
        return subprocess.run(cmd, cwd=self.folder, capture_output=True, text=True, check=False).returncode

    def read(self, filename="certificates_summary.json"):
        return json.loads((self.folder / filename).read_text())

    def test_scopes_and_mode(self):
        self.assertEqual(self.execute(), 2)
        full = self.read()
        self.assertIs(full["diagnostics_passed"], True)
        self.assertIs(full["all_passed"], False)
        self.assertEqual(full["certification_status"], "not_established")
        for name in ("cert_partA.json", "cert_partB.json"):
            self.assertEqual(self.read(name)["run_id"], full["run_id"])
        self.assertEqual(self.execute("--part-a", "--diagnostics-only"), 0)
        self.assertNotEqual(self.read("cert_partA.json")["run_id"], full["run_id"])
        self.assertEqual(self.read(), full)
        self.assertEqual(self.read("cert_partB.json")["run_id"], full["run_id"])

    def test_strict_fresh_payload_required(self):
        self.assertEqual(self.execute("--part-a", "--diagnostics-only"), 0)
        prior = self.read("cert_partA.json")["run_id"]
        self.fixture("C1", error=True)
        self.fixture("C2", flag=False)
        self.assertEqual(self.execute("--part-a", "--diagnostics-only"), 1)
        part = self.read("cert_partA.json")
        self.assertNotEqual(part["run_id"], prior)
        self.assertIs(part["diagnostics_passed"], False)
        self.assertEqual(part["certificates"]["C1"]["status"], "error")
        self.assertNotIn("diagnostic", part["certificates"]["C1"])
        self.assertEqual(part["certificates"]["C2"]["status"], "failed")
        self.fixture("C1", flag=1)
        self.fixture("C2", omit="results")
        self.assertEqual(self.execute("--part-a", "--diagnostics-only"), 1)
        self.assertEqual([v["status"] for v in self.read("cert_partA.json")["certificates"].values()],
                         ["error", "error"])

    def test_optimized_parent_cannot_skip_assertions(self):
        self.assertEqual(self.execute("--part-a", "--diagnostics-only", optimize=True), 1)
        self.assertIs(self.read("cert_partA.json")["diagnostics_passed"], False)


if __name__ == "__main__":
    unittest.main()
