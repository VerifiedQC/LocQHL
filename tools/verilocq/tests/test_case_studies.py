"""All paper examples and adversarial regressions."""

from contextlib import redirect_stdout
from dataclasses import replace
import io
import json
from unittest.mock import patch
import unittest

from verilocq import (Gate, If, Process, Program, Unsupported,
                       Variable, check_implication, seq)
from verilocq.__main__ import main
from verilocq.bbpssw import example, verify_specification, bounds, definitions, THETA
from verilocq import program, SourceError, verify
from verilocq.examples import (audit_pair_orders, audit_teleportation_orders,
                                entanglement_swapping, remote_cnot, teleportation)


class AdditionalFiniteExamples(unittest.TestCase):
    def test_swapping_and_both_orders(self):
        case = entanglement_swapping()
        self.assertTrue(case.verify().verified)
        self.assertTrue(audit_pair_orders(case).verified)

    def test_nonlocal_cnot_and_both_orders(self):
        case = remote_cnot()
        self.assertTrue(case.verify().verified)
        self.assertTrue(audit_pair_orders(case).verified)

    def test_missing_corrections_in_new_examples(self):
        for factory in (entanglement_swapping, remote_cnot):
            for correction in ("X", "Z"):
                with self.subTest(factory=factory.__name__, correction=correction):
                    report = factory(correction).verify()
                    self.assertFalse(report.verified)
                    self.assertTrue(any(o.status == "FAILED" for o in report.obligations))


class ReviewRegressions(unittest.TestCase):
    def test_channel_audit_does_not_hide_a_relevant_initial_scratch_bit(self):
        case = teleportation()
        alice, bob = case.program.processes
        changed = replace(alice, init=seq(If(case.symbols["m1"] == 1,
                                            seq(Gate("X", ("A1",)))), alice.init))
        case.program = replace(case.program, processes=(changed, bob))
        self.assertFalse(case.verify().verified)
        audits = audit_teleportation_orders(case)
        self.assertEqual({a["initial_classical"]["m1"] for a in audits}, {0, 1})
        self.assertTrue(any(not a["identity_channel"] for a in audits))

    def test_public_implication_rejects_duplicate_variable_declarations(self):
        program = Program("invalid", (Variable("x", "P", (0,)), Variable("x", "P", (1,))),
                          ("q",), (Process("P", ("q",), (), ()),))
        with self.assertRaises(Unsupported):
            check_implication(program, True, False, "must not prove False")

    def test_json_and_audits_produce_one_valid_document(self):
        output = io.StringIO()
        with patch("sys.argv", ["verilocq", "--case", "teleportation", "--json", "--audit-orders"]):
            with redirect_stdout(output):
                result = main()
        document = json.loads(output.getvalue())
        self.assertEqual(result, 0)
        self.assertEqual(document["status"], "VERIFIED")
        self.assertEqual(len({a["order"] for a in document["case_studies"][0]["audits"]}), 2)

    def test_report_html_contains_no_table(self):
        rendered = teleportation().verify()._repr_html_()
        self.assertNotIn("<table", rendered.lower())
        self.assertIn("<pre>", rendered)


class DistillationInputTests(unittest.TestCase):
    def test_missing_hoare_proof_prevents_verification(self):
        with patch("verilocq.hoare.prove_distributed", return_value=None):
            report = verify_specification(example())
        self.assertFalse(report.verified)
        self.assertTrue(any(o.status == "INCOMPLETE" for o in report.obligations))

    def test_unrelated_valid_proof_cannot_replace_requested_goal(self):
        from verilocq import hoare as h
        unrelated = h.Proof("Skip", h.Assertion(True, h.I), (), h.Assertion(True, h.I))
        with patch("verilocq.hoare.prove_distributed", return_value=unrelated):
            report = verify_specification(example())
        self.assertFalse(report.verified)
        self.assertIn("requested program and specification", report.obligations[-1].detail)

    def test_missing_induction_proof_prevents_verification(self):
        with patch("verilocq.indexed.effect_induction", return_value=None):
            report = verify_specification(example())
        self.assertFalse(report.verified)

    def test_complete_parametric_program(self):
        report = verify_specification(example())
        self.assertTrue(report.verified, str(report))
        self.assertIn("symbolic indexed arrays", report.mode)
        self.assertEqual(report.backend.varmap["kA"].domain, None)

    def test_cli_submits_both_triples_to_generic_verifier(self):
        for omitted in (None, "Alice", "Bob"):
            output = io.StringIO()
            args = ["verilocq", "--case", "distillation", "--json"]
            if omitted:
                args += ["--omit-bilateral-gate", omitted]
            with patch("sys.argv", args), redirect_stdout(output):
                result = main()
            document = json.loads(output.getvalue())
            self.assertEqual(result, 0 if omitted is None else 1)
            entry = document["case_studies"][0]
            self.assertIn("symbolic indexed arrays", entry["mode"])
            self.assertEqual(entry["status"], "VERIFIED" if omitted is None else "NOT_VERIFIED")

    def test_corrupting_a_recorded_measurement_outcome_fails(self):
        source = example().source.replace("mA := M[a_t[kA]];", "mA := M[a_t[kA]]; mA := 1-mA;")
        self.assertFalse(verify_specification(program(source)).verified)

    def test_proof_parameter_cannot_become_an_executable_variable(self):
        source = example().source.replace("kA := 0;", "kA := n;")
        with self.assertRaises(Unsupported):
            verify_specification(program(source))

    def test_reusing_the_same_resource_index_fails(self):
        source = example().source.replace("kA := kA + 1;", "kA := kA;")
        self.assertFalse(verify_specification(program(source)).verified)

    def test_werner_bounds_are_exact_and_validate_arguments(self):
        report = verify_specification(example())
        result = bounds(report, fidelity="4/5", attempts=1).values
        self.assertEqual(result["accepted_mass_lower_bound"], result["p"])
        self.assertEqual(result["bell_overlap_lower_bound"], result["g"])
        self.assertGreater(result["asymptotic_fidelity"], result["input_fidelity"])
        self.assertIn("Independent", result["assumption"])
        for fidelity in (0.8, "1/2", "1", "1/0", "sqrt(2)"):
            with self.subTest(fidelity=fidelity), self.assertRaises(SourceError):
                bounds(report, fidelity=fidelity)
        with self.assertRaises(SourceError):
            bounds(report, attempts=0)

    def test_broken_protocol_cannot_export_successful_bounds(self):
        with self.assertRaises(SourceError):
            bounds(verify_specification(example("Alice")))

    def test_unrelated_successful_triple_cannot_authorize_bounds(self):
        # A zero quantum pre/invariant proves no positive output mass.
        from verilocq.bbpssw import RANK
        p = example("Alice")
        report = verify("{true;Zero}", p, "{true;Zero}",
                        invariant=f"{{({THETA}) and kA<n;Zero}}",
                        decreases=RANK, definitions=definitions())
        self.assertTrue(report.verified, report.details())
        with self.assertRaises(SourceError):
            bounds(report)

    def test_array_factor_order_changes_are_actually_checked(self):
        from verilocq.bbpssw import RANK, ACCEPTED
        report = verify("{true;E_good(0,n)}", example(), f"{{{ACCEPTED};BellPair(kA,n)}}",
                        invariant=f"{{({THETA}) and kA<n;K_good(kA,mA,mB,n)}}", decreases=RANK,
                        definitions=definitions(registers=("a_t","b_c","a_c","b_t")))
        self.assertFalse(report.verified)

    def test_weakening_invariant_cannot_hide_acceptance_of_wrong_outcomes(self):
        source = example().source.replace("if mA = rA then", "if true then").replace("if mB = rB then", "if true then")
        theta = THETA.replace(" and (doneA => mA=mB)", "")
        self.assertFalse(verify_specification(program(source), theta=theta).verified)

    def test_cli_example_source_matches_notebook(self):
        from test_hoare_interface import definitions as notebook_sources
        self.assertEqual(example().source, program(notebook_sources()["distill"]).source)


if __name__ == "__main__":
    unittest.main()
