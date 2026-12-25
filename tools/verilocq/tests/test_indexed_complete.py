"""Complete Rocq proofs of indexed programs for every number of attempts."""
import os
import re
import shutil
import tempfile
import unittest
from pathlib import Path

import sympy as sp

from verilocq import program, assertion, verify, IndexedDefinitions, PredicateDefinition, Unsupported
from verilocq.bbpssw import example, verify_specification
from verilocq.indexed import first_acceptance
from verilocq.quantum import projector
from verilocq.rocq_indexed_complete import (FORBIDDEN, ALLOWED_AXIOMS, rocq_indexed_complete,
                                            save_rocq_complete)

PROOFS = Path(__file__).resolve().parents[1] / "verilocq" / "proofs"

# A retry protocol unlike distillation: two arrays per attempt, no CNOT, and
# Bob flips his qubit before measuring, so an attempt is accepted exactly
# when the two qubits differ.
FLIP = """program FlipRetry {
  process Alice {
    array a; nat kA; bit mA, rA; bool doneA, sentA, recvA;
    kA := 0; rA := 0; doneA := false;
    mA := M[a[kA]];
    sentA := false; recvA := false;
    do
      [] send: not doneA and not sentA; c_A!mA ->
        sentA := true;
        if sentA and recvA then
          if mA = rA then doneA := true;
          else kA := kA + 1; mA := M[a[kA]]; sentA := false; recvA := false; fi;
        fi;
      [] receive: not doneA and not recvA; c_B?rA ->
        recvA := true;
        if sentA and recvA then
          if mA = rA then doneA := true;
          else kA := kA + 1; mA := M[a[kA]]; sentA := false; recvA := false; fi;
        fi;
    od
  }
  ||
  process Bob {
    array b; nat kB; bit mB, rB; bool doneB, sentB, recvB;
    kB := 0; rB := 0; doneB := false;
    X[b[kB]]; mB := M[b[kB]];
    sentB := false; recvB := false;
    do
      [] send: not doneB and not sentB; c_B!mB ->
        sentB := true;
        if sentB and recvB then
          if mB = rB then doneB := true;
          else kB := kB + 1; X[b[kB]]; mB := M[b[kB]]; sentB := false; recvB := false; fi;
        fi;
      [] receive: not doneB and not recvB; c_A?rB ->
        recvB := true;
        if sentB and recvB then
          if mB = rB then doneB := true;
          else kB := kB + 1; X[b[kB]]; mB := M[b[kB]]; sentB := false; recvB := false; fi;
        fi;
    od
  }
}"""

THETA = """kA=kB and (doneA <=> doneB)
and (sentA <=> recvB) and (sentB <=> recvA)
and (recvA => rA=mB) and (recvB => rB=mA)
and (doneA <=> (sentA and recvA)) and (doneA => mA=mB)"""
RANK = "2*(n-kA)-[sentA]-[recvA]"
ACC = "doneA and doneB and kA=kB and kA<n"


def flip_definitions():
    ket = lambda bits: sp.Matrix([1 if i == int(bits, 2) else 0 for i in range(4)])
    predicates = {"K": PredicateDefinition(("k", "u", "v", "n"),
        'choose("k<n", choose("u=v", I, tensor(identity(0,k+1), E(k+1,n))), Zero)')}
    return IndexedDefinitions(("a", "b"), {"a": "kA", "b": "kB"},
        {"Differ": projector(ket("01")) + projector(ket("10")), "Same": projector(ket("00")) + projector(ket("11"))},
        parameters={"n": 1}, families=(first_acceptance("E", "Differ", "Same"),), predicates=predicates)


def flip_report(source=FLIP):
    return verify("{ true ; E(0,n) }", program(source), f"{{ {ACC} ; I }}",
                  invariant=assertion(f"({THETA}) and kA<n", "K(kA,mA,mB,n)"), decreases=RANK,
                  definitions=flip_definitions())


class CompleteIndexedExportTests(unittest.TestCase):
    def test_proof_procedures_mention_no_protocol(self):
        for name in ("indexed_blocks.v.inc", "indexed_nf.v.inc", "indexed_tactics.v.inc"):
            text = (PROOFS / name).read_text()
            for word in ("distill", "Distill", "Bell", "Good", "Pass", "Rej", "a_c", "kA", "BBPSSW"):
                self.assertIsNone(re.search(rf"\b{word}", text), f"{name} mentions {word}")

    def test_distillation_exports_are_complete_proofs(self):
        for kind in ("pass", "good"):
            text = rocq_indexed_complete(verify_specification(example(), kind).certificate())
            for word in FORBIDDEN:
                self.assertNotIn(word, text)
            self.assertIn("Theorem distillation_correct_complete", text)
            self.assertIn("Variable N : nat.", text)
            self.assertIn("(b_eq (e_var v_n) (e_int (Z.of_nat N)))", text)
            self.assertTrue(text.rstrip().endswith("Print Assumptions VeriLocQ_Distillation.distillation_correct_complete."))

    def test_another_block_size_and_gate(self):
        report = flip_report()
        self.assertTrue(report.verified, report.details())
        text = rocq_indexed_complete(report.certificate())
        self.assertIn("Local Notation dim := (2 * (N + 1))%nat.", text)
        self.assertIn("pad_u dim (position a) σx", text)
        self.assertNotIn("pad_ctrl dim", text.split("Definition sigma", 1)[0].split("Definition gates", 1)[1])

    def test_unsupported_gate_is_rejected(self):
        report = flip_report(FLIP.replace("X[b[kB]]", "H[b[kB]]"))
        with self.assertRaisesRegex(Unsupported, "gates X and CNOT"):
            rocq_indexed_complete(report.certificate())


class CompleteIndexedRocqTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.repository = Path(os.environ.get("LOCQHL_ROCQ", str(Path.home() / "LocQHL")))
        if not shutil.which("rocq") or not (cls.repository / "Core" / "Rules.v").is_file():
            raise unittest.SkipTest("Rocq and LocQHL sources are required to check complete proofs")

    def check(self, report, name):
        with tempfile.TemporaryDirectory() as temp:
            result = save_rocq_complete(report.certificate(), Path(temp) / f"{name}.v", self.repository)
        self.assertEqual(result["status"], "PROOF_CHECKED")
        self.assertTrue(result["proof_complete"])
        allowed = {a.rsplit(".", 1)[-1] for a in ALLOWED_AXIOMS}
        self.assertLessEqual({a.rsplit(".", 1)[-1] for a in result["axioms"]}, allowed)

    def test_second_protocol_is_proved_for_every_number_of_attempts(self):
        self.check(flip_report(), "FlipRetry")

    def test_both_distillation_triples_are_proved_for_every_number_of_attempts(self):
        for kind in ("pass", "good"):
            self.check(verify_specification(example(), kind), f"Distillation_{kind}")


if __name__ == "__main__":
    unittest.main()
