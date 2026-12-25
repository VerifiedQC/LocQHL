"""Protocol-independent indexed verification and export regressions."""
import json
import copy
from dataclasses import replace
import re
import os
import shutil
import tempfile
from pathlib import Path
import unittest

import sympy as sp

from verilocq import program, assertion, verify, IndexedDefinitions, PredicateDefinition, SourceError, Unsupported
from verilocq.bbpssw import definitions
from tests.test_hoare_interface import definitions as notebook_sources, THETA, RANK, ACC


COUNTDOWN = """program Countdown {
 process Producer {
   array data; nat cursor; bit measured;
   cursor := 2;
   do [] cursor>0; tick!0 ->
     X[data[cursor]]; measured := M[data[cursor]]; cursor := cursor-1;
   od
 } || process Consumer {
   array spare; nat left; bit received;
   left := 2;
   do [] left>0; tick?received -> left := left-1; od
 }
}"""


class IndexedProgramTests(unittest.TestCase):
    def countdown(self, source=COUNTDOWN, rank="cursor", **kwargs):
        env = IndexedDefinitions(("data", "spare"), {"data": "cursor", "spare": "left"}, {"One": sp.eye(4)})
        return verify("{true;I}", program(source), "{cursor=0 and left=0;I}",
                      invariant="{cursor=left;I}", decreases=rank, definitions=env, **kwargs)

    def test_countdown_uses_same_rules_without_distillation_roles_or_horizon(self):
        report = self.countdown()
        self.assertTrue(report.verified, report.details())
        cert = report.certificate()
        rules = {n["rule"] for n in cert["specification"]["generated_derivation"]["steps"]}
        self.assertTrue({"Unitary", "Meas", "Seq", "Distributed-tot"} <= rules)
        output = report.rocq_goals()
        self.assertIn("r_cell q_data (e_var v_cursor)", output)
        self.assertIn("Lemma countdown_derivable", output)
        self.assertIn("eapply Distributed_tot", output)
        self.assertNotIn("Admitted.", output)
        self.assertNotIn("E_good", output)

    def test_wrong_rank_and_changed_body_do_not_reuse_a_success(self):
        for report in (self.countdown(rank="0"), self.countdown(COUNTDOWN.replace("left-1", "left+1"))):
            self.assertFalse(report.verified)
            certificate = report.certificate()
            self.assertFalse(certificate["specification"]["generated_derivation"]["checked"])
            self.assertIn("Lemma countdown_derivable", report.rocq_goals())

    def test_export_consumes_derivation_boundaries_but_never_trusts_verdict(self):
        from verilocq.rocq import rocq_goals
        certificate = self.countdown().certificate()
        output = rocq_goals(certificate)
        certificate["tool"]["verdict"] = "NOT_VERIFIED"
        certificate["specification"]["generated_derivation"]["checked"] = False
        self.assertEqual(output, rocq_goals(certificate))
        tree = certificate["specification"]["generated_derivation"]
        tree["steps"][tree["root"]]["post"] = copy.deepcopy(tree["steps"][tree["root"]]["pre"])
        with self.assertRaisesRegex(Unsupported, "boundaries"):
            rocq_goals(certificate)

    def test_implicit_distillation_specifications_are_no_longer_selected(self):
        with self.assertRaisesRegex(SourceError, "explicit IndexedDefinitions"):
            verify("{true;I}", program(COUNTDOWN), "{true;I}", invariant="{true;I}", decreases="cursor")

    def test_nonlocal_indices_and_proof_parameter_access_rejected(self):
        with self.assertRaises(Unsupported):
            self.countdown(COUNTDOWN.replace("data[cursor]", "data[left]"))
        env = IndexedDefinitions(("data", "spare"), {"data": "cursor", "spare": "left"}, {"One": sp.eye(4)}, parameters={"limit": 1})
        with self.assertRaises(Unsupported):
            program(COUNTDOWN.replace("cursor := 2", "cursor := limit"))._lower(indexed=env)

    def test_arbitrary_quantum_definitions_are_read_not_recognized_by_name(self):
        env = IndexedDefinitions(("q",), {"q": "i"}, {"P": sp.diag(1,0)})
        from verilocq.indexed_program import NaturalVariable
        symbols = {"i": NaturalVariable("i", "Owner").symbol}
        env.predicates["Custom"] = PredicateDefinition(("x",), 'local("P",x)')
        q = env.compile("Custom(i)", symbols)
        self.assertEqual(q.args[0].args[0], "P")
        env.predicates["Custom"] = PredicateDefinition(("x",), 'Custom(x)')
        with self.assertRaises(SourceError):
            env.compile("Custom(i)", symbols)


class DistillationGenericTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = notebook_sources()["distill"]

    def check(self, source, theta, rank, acc, pre, inv, post, env):
        return verify(assertion("true", pre), program(source), assertion(acc, post),
                      invariant=assertion(theta, inv), decreases=rank, definitions=env)

    def test_consistent_alpha_renaming_including_arrays_and_horizon(self):
        names = {"Alice":"Sender", "Bob":"Receiver", "kA":"roundS", "kB":"roundR", "n":"limit",
                 "a_c":"storageS", "a_t":"probeS", "b_c":"storageR", "b_t":"probeR"}
        for name in ("mA", "mB", "rA", "rB", "doneA", "doneB", "sentA", "sentB", "recvA", "recvB"):
            names[name] = "renamed_" + name
        rename = lambda s: re.sub(r"\b(" + "|".join(names) + r")\b", lambda m: names[m[0]], s)
        env = definitions(registers=("storageS","storageR","probeS","probeR"),
                          counters=("roundS","roundR","roundS","roundR"), horizon="limit")
        report = self.check(rename(self.source), rename(THETA+" and kA<n"), rename(RANK), rename(ACC),
                            rename("E_good(0,n)"), rename("K_good(kA,mA,mB,n)"), rename("BellPair(kA,n)"), env)
        self.assertTrue(report.verified, report.details())
        self.assertIn("v_roundS", report.rocq_goals())
        self.assertNotIn("v_kA", report.rocq_goals())

    def test_removed_gate_fails_against_the_same_explicit_specification(self):
        report = self.check(self.source.replace("CNOT[a_c[kA],a_t[kA]];", "skip;"), THETA+" and kA<n", RANK, ACC,
                            "E_good(0,n)", "K_good(kA,mA,mB,n)", "BellPair(kA,n)", definitions())
        self.assertFalse(report.verified)


class IndexedRocqTests(unittest.TestCase):
    def test_dynamic_gate_placement_and_total_defaults_against_exact_matrices(self):
        from verilocq.quantum import CNOT, embed
        from verilocq.rocq import check_rocq_goals
        repository = Path(os.environ.get("LOCQHL_ROCQ", str(Path.home()/"LocQHL")))
        if not shutil.which("rocq") or not (repository/"Core/Rules.v").is_file():
            self.skipTest("Rocq and LocQHL sources are required for indexed integration checks")
        source = COUNTDOWN.replace("array data;", "array data, extra;").replace("X[data[cursor]]", "CNOT[data[cursor],extra[cursor]]")
        env = IndexedDefinitions(("data", "spare", "extra"),
                                 {"data": "cursor", "spare": "left", "extra": "cursor"}, {"One": sp.eye(8)})
        report = verify("{true;I}", program(source), "{cursor=0 and left=0;I}",
                        invariant="{cursor=left;I}", decreases="cursor", definitions=env)
        self.assertTrue(report.verified, report.details())
        expected = embed(CNOT, (1,3), 4)
        claims = []
        for row in range(16):
            for column in range(16):
                value = "C1" if expected[row,column] == 1 else "C0"
                claims.append(f"VeriLocQ_Countdown.gates 4 placement VeriLocQ_Countdown.u_CNOT [] "
                              f"[qv_cell VeriLocQ_Countdown.q_data 1; qv_cell VeriLocQ_Countdown.q_extra 1] "
                              f"{row}%nat {column}%nat = {value}")
        probe = '''
Module PlacementProbe.
Definition placement (q : qvar) : nat :=
  match q with qv_cell a i => (a+i) mod 4 | qv_name a => a mod 4 end.
Lemma dynamic_gate_entries_match :
''' + "\n /\\ ".join(claims) + '''.
Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma duplicated_positions_have_a_unitary_default :
  VeriLocQ_Countdown.gates 4 placement VeriLocQ_Countdown.u_CNOT []
    [qv_cell 0%nat 0%nat; qv_cell 0%nat 0%nat] = I (2^4).
Proof. reflexivity. Qed.
Lemma boolean_is_not_a_natural_store_value :
  VeriLocQ_Countdown.relations 3%nat [v_bool true; v_int 0%Z] = false.
Proof. reflexivity. Qed.
End PlacementProbe.
'''
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)/"IndexedPlacement.v"
            path.write_text(report.rocq_goals() + probe)
            result = check_rocq_goals(path, repository)
        self.assertEqual(result["status"], "GOALS_TYPECHECKED")
        self.assertFalse(result["proof_complete"])


if __name__ == "__main__":
    unittest.main()
