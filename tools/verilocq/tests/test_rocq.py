"""Goal export against real LocQHL definitions, including semantic probes."""

import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from verilocq import Unsupported, assertion, program, verify
from verilocq.rocq import _Scalar, check_rocq_goals, rocq_goals, save_rocq_goals
from tests.test_frontend import notebook_cells


def finite_reports():
    namespace = {"program": program, "verify": verify, "assertion": assertion}
    prefixes = ("rsp =", "rsp_report =", "bad_rsp =", "bad_rsp_report =", "tele =", "tele_report =",
                "swap =", "swap_report =", "cnot =", "cnot_report =", "phase_choice =", "phase_report =")
    for source in notebook_cells():
        if source.startswith(prefixes):
            exec(source, namespace)
    return {name: namespace[name] for name in ("rsp_report", "bad_rsp_report", "tele_report", "swap_report", "cnot_report", "phase_report")}


class RocqExportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.reports = finite_reports()

    def test_all_finite_protocols_export_and_failed_checks_are_not_proofs(self):
        for name, report in self.reports.items():
            with self.subTest(case=name):
                text = report.rocq_goals()
                self.assertIn("From Locqhl.Core Require Import", text)
                self.assertIn("eapply Distributed_tot", text)
                self.assertIn("eapply soundness_tot", text)
                self.assertNotIn("Admitted.", text)
                self.assertNotIn("Axiom ", text)
                self.assertEqual(text.count("\nGoal "), text.count("\nAbort."))
        self.assertFalse(self.reports["bad_rsp_report"].verified)

    def test_auto_cli_propagates_budget_and_completion_status(self):
        from contextlib import redirect_stdout
        from io import StringIO
        from unittest.mock import patch
        from verilocq.rocq import main
        with tempfile.TemporaryDirectory() as temp:
            certificate=Path(temp)/'input.json';certificate.write_text('{}')
            output=Path(temp)/'Proof.v'
            arguments=['verilocq.rocq',str(certificate),'-o',str(output),'--auto','--timeout','7']
            for complete,exit_code in ((True,0),(False,1)):
                with patch('sys.argv',arguments), patch('verilocq.rocq_auto.save_rocq_auto',return_value={'proof_complete':complete}) as save, redirect_stdout(StringIO()):
                    self.assertEqual(main(),exit_code)
                    self.assertEqual(save.call_args.kwargs['timeout'],7)

    def test_partial_gate_family_requires_reachable_selector_coverage(self):
        for initialization, allowed in (("", False), ("s := 0;", True), ("s := 1;", False)):
            source = "program FreshFamily {gate G {0:I;} process Owner {qubit q; bit s; " + initialization + " G(s)[q];}}"
            report = verify(program(source), pre=assertion("true", "Zero[q]"), post=assertion("true", "Zero[q]"))
            certificate = report.certificate()
            certificate["tool"]["verdict"] = "VERIFIED"
            if allowed:
                self.assertIn("Definition local_gate_", rocq_goals(certificate))
            else:
                with self.assertRaisesRegex(Unsupported, "defined source case"):
                    rocq_goals(certificate)

    def test_json_round_trip_and_python_status_do_not_change_rocq_goals(self):
        certificate = json.loads(json.dumps(self.reports["rsp_report"].certificate()))
        expected = rocq_goals(certificate)
        certificate["tool"]["verdict"] = "NOT_VERIFIED"
        for premise in certificate["premises"]:
            premise["status"] = "FAILED"
            premise["evidence"] = {"kind": "none"}
        self.assertEqual(rocq_goals(certificate), expected)

    def test_case_study_structure_and_explicit_remaining_proof_inputs(self):
        source = self.reports["tele_report"].rocq_goals()
        sections = ["(* Names *)", "Definition tele : program", "Definition tele_pre",
                    "Record tele_obligations", "Section Derivation.",
                    "Lemma tele_initialization", "Lemma tele_derivable", "Theorem teleportation"]
        positions = [source.index(section) for section in sections]
        self.assertEqual(positions, sorted(positions))
        self.assertIn("Context (remaining : tele_obligations).", source)
        self.assertIn("Goal tele_obligations.", source)
        for rule in ("eapply Seq", "apply Unitary", "apply Assign", "apply If"):
            self.assertIn(rule, source)
        for rule in ("apply Meas", "apply Aux_Subst", "eapply Branch_Accum"):
            self.assertIn(rule, source)
        self.assertNotRegex(source, r"pending_\w+_measurement")
        self.assertNotIn("semantics_of_derivation", source)
        self.assertNotIn("Definition goal_initialization", source)

    def test_teleportation_export_has_no_case_specific_proof_injection(self):
        certificate = self.reports["tele_report"].certificate()
        source = rocq_goals(certificate)
        for lemma in ("tele_program_well_formed", "tele_rank_nonnegative",
                      "tele_no_deadlock", "tele_post_effect", "tele_invariant_effect",
                      "tele_exit_entails"):
            self.assertNotIn("Lemma " + lemma, source)
        self.assertEqual(source.count("(* PENDING:"), 12)
        self.assertIn("pending_interpretation remaining", source)
        certificate["tool"]["verdict"] = "NOT_VERIFIED"
        for premise in certificate["premises"]:
            premise["status"] = "FAILED"
        self.assertEqual(rocq_goals(certificate), source)
        renamed = copy.deepcopy(certificate)
        renamed["program"]["name"] = "RenamedTeleportation"
        renamed_source = rocq_goals(renamed)
        self.assertEqual(renamed_source.count("(* PENDING:"), 12)
        for rule in ("apply Meas", "apply Aux_Subst", "eapply Branch_Accum"):
            self.assertIn(rule, renamed_source)
        # Changing a concrete matrix must not select a different proof path.
        changed = copy.deepcopy(certificate)
        changed["matrices"][0]["entries"][0][0] = "Integer(7)"
        fallback = rocq_goals(changed)
        self.assertNotIn("Lemma tele_invariant_effect", fallback)
        self.assertIn("pending_tele_initialization_0_effect", fallback)
        self.assertEqual(fallback.count("(* PENDING:"), 12)

    def test_finite_domains_phase_range_and_state_normalization_are_explicit(self):
        rsp = self.reports["rsp_report"].rocq_goals()
        self.assertIn("Hypothesis domain_alpha", rsp)
        self.assertIn("f_and domains", rsp)
        self.assertIn("Cexp angle_alpha", rsp)
        self.assertIn("Variables theta_psi phi_psi : R.", self.reports["tele_report"].rocq_goals())
        cnot = self.reports["cnot_report"].rocq_goals()
        self.assertIn("Hypothesis normalized_psi", cnot)
        self.assertIn("amp_psi_3", cnot)

    def test_rejects_indexed_unknown_and_executable_scalar_input_without_writing(self):
        base = self.reports["rsp_report"].certificate()
        indexed = copy.deepcopy(base)
        indexed["specification"]["hoare_triples"] = [{}]
        with self.assertRaisesRegex(Unsupported, "indexed distillation"):
            rocq_goals(indexed)
        bad_op = copy.deepcopy(base)
        bad_op["specification"]["variant"]["ast"] = {"kind": "div", "args": []}
        with self.assertRaisesRegex(Unsupported, "Unsupported classical operation"):
            rocq_goals(bad_op)
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "Goals.v"
            output.write_text("keep me")
            with self.assertRaises(Unsupported):
                save_rocq_goals(indexed, output)
            self.assertEqual(output.read_text(), "keep me")
            attack = f"__import__('pathlib').Path({str(Path(temp) / 'executed')!r}).touch()"
            with self.assertRaises(Unsupported):
                _Scalar({}).entry(attack)
            self.assertFalse((Path(temp) / "executed").exists())

    def test_unsupported_square_roots_are_not_silently_made_real(self):
        with self.assertRaises(Unsupported):
            _Scalar({"x": ("real", "x")}).entry("Pow(Symbol('x'), Rational(1, 2))")


class RocqIntegrationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.repository = Path(os.environ.get("LOCQHL_ROCQ", str(Path.home() / "LocQHL")))
        if not shutil.which("rocq") or not (cls.repository / "Core" / "Soundness.vo").is_file():
            raise unittest.SkipTest("Set LOCQHL_ROCQ to a built LocQHL repository to compile exported goals")
        cls.reports = finite_reports()

    def compile(self, source, extra=""):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "Goals.v"
            # Probes are inside the generated module and parameter section.
            path.write_text(source.replace("End Parameters.", extra + "\nEnd Parameters."))
            result = subprocess.run(["rocq", "compile", "-R", str(self.repository / "third_party" / "QuantumLib"), "QuantumLib",
                                     "-Q", str(self.repository / "Core"), "Locqhl.Core", str(path)], capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout[-1000:] + result.stderr)

    def test_every_finite_example_compiles_with_actual_rules(self):
        for name, report in self.reports.items():
            with self.subTest(case=name):
                self.compile(report.rocq_goals())
        renamed = copy.deepcopy(self.reports["tele_report"].certificate())
        renamed["program"]["name"] = "RenamedTeleportation"
        self.compile(rocq_goals(renamed))

    def test_automation_handles_a_new_counter_protocol_and_rejects_false_ranks(self):
        from verilocq.rocq_auto import save_rocq_auto
        source = '''program CounterHandshake {
          process Receiver { qubit storage; int received in 0..2; bit payload;
            received := 0;
            do [] take: received < 2; wire?payload -> received := received+1; od }
          || process Sender { qubit data; int issued in 0..2;
            issued := 0;
            do [] give: issued < 2; wire!issued -> issued := issued+1; od }
        }'''
        for bad_rank, bad_step in ((False, False), (True, False), (False, True)):
            with self.subTest(bad_rank=bad_rank, bad_step=bad_step):
                text = source.replace('issued := issued+1', 'issued := issued') if bad_step else source
                report = verify('{true; I}', program(text), '{true; I}',
                                invariant='{issued=received; I}', decreases='0-issued' if bad_rank else '2-issued')
                certificate = report.certificate()
                certificate['tool']['verdict'] = 'VERIFIED'
                with tempfile.TemporaryDirectory() as temp:
                    path = Path(temp) / 'Generated.v'
                    result = save_rocq_auto(certificate, path, self.repository)
                    attempts = {a['condition']: a for a in result['attempts']}
                    self.assertTrue(attempts['pending_counterhandshake_program']['proved'])
                    self.assertTrue(attempts['pending_counterhandshake_no_deadlock']['proved'])
                    self.assertEqual(attempts['pending_counterhandshake_nonnegative']['proved'], not bad_rank)
                    self.assertEqual(attempts['pending_counterhandshake_pair_0_decreases_boundary']['proved'], not bad_step)
                    self.assertEqual(result['proof_complete'], not bad_rank and not bad_step)
                    exported = path.read_text()
                    self.assertEqual(result['open_goals'], exported.count('(* PENDING:'))
                    self.assertNotIn('Admitted.', exported)
                    self.assertNotIn('Axiom ', exported)

    def test_automation_preserves_existing_file_if_final_compilation_fails(self):
        from unittest.mock import patch
        from verilocq.rocq_auto import _Automation, save_rocq_auto
        report = verify('{true; I}', program('program AnyName { process A { qubit q; skip; } }'), '{true; I}')
        assemble = _Automation.assemble
        def broken(auto, proofs):
            return assemble(auto, proofs) + '\nLemma invalid : False. Proof. exact Logic.I. Qed.\n'
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / 'Existing.v'
            path.write_text('keep this file')
            with patch.object(_Automation, 'assemble', broken):
                with self.assertRaises(Unsupported):
                    save_rocq_auto(report.certificate(), path, self.repository)
            self.assertEqual(path.read_text(), 'keep this file')

    def test_local_and_partial_modes_compile(self):
        p = program("program Local { process A { qubit q; bit m; bool d; H[q]; m := M[q]; if m=1 then X[q]; fi; q := |0>; } }")
        report = verify("{ true ; I }", p, "{ true ; I }")
        self.compile(report.rocq_goals())
        from verilocq.verifier import verify_distributed
        rsp = self.reports["rsp_report"]
        spec = rsp.specification
        partial = verify_distributed(rsp.backend, spec["pre"], spec["invariant"], spec["post"])
        self.compile(partial.rocq_goals())

    def test_target_order_and_classical_semantics_compute_correctly(self):
        p = program("program Positions { process A { qubit a, b; bit x; H[a]; H[b]; CNOT[b,a]; } }")
        report = verify("{ true ; I }", p, "{ true ; I }")
        self.compile(report.rocq_goals(), r'''
Example h_on_a : gates u_H [] [qv_name q_a] 0%nat 2%nat = Cmult (RtoC (1/2)%R) (RtoC (sqrt 2)).
Proof.
 cbv -[sqrt Cexp Rinv Cinv Cdiv Cmult Cplus Copp Cconj RtoC].
 autorewrite with C_db. rewrite ?Cinv_sqrt2_proper. autorewrite with C_db.
 apply c_proj_eq; cbn -[sqrt Cexp Rinv]; autorewrite with R_db; ring.
Qed.
Example h_on_b : gates u_H [] [qv_name q_b] 0%nat 1%nat = Cmult (RtoC (1/2)%R) (RtoC (sqrt 2)).
Proof.
 cbv -[sqrt Cexp Rinv Cinv Cdiv Cmult Cplus Copp Cconj RtoC].
 autorewrite with C_db. rewrite ?Cinv_sqrt2_proper. autorewrite with C_db.
 apply c_proj_eq; cbn -[sqrt Cexp Rinv]; autorewrite with R_db; ring.
Qed.
Example reversed_cnot : gates u_CNOT [] [qv_name q_b; qv_name q_a] 3%nat 1%nat = C1.
Proof.
 cbv -[sqrt Cexp Rinv Cinv Cdiv Cmult Cplus Copp Cconj RtoC].
 autorewrite with C_db. rewrite ?Cinv_sqrt2_proper. autorewrite with C_db.
 apply c_proj_eq; cbn -[sqrt Cexp Rinv]; autorewrite with R_db; ring.
Qed.
Example domain_rejects_wrong_type : formula_holds sigma (fun _ => v_real 0) domains = false.
Proof. reflexivity. Qed.
Example integer_add : functions 0%nat [v_int (-3); v_int 5] = v_int 2.
Proof. reflexivity. Qed.
Example bool_ite : functions 4%nat [v_bool false; v_int 3; v_int 2] = v_int 2.
Proof. reflexivity. Qed.
Example finite_range : relations r_lt [v_int 0; v_int 2] = true.
Proof. reflexivity. Qed.
''')

    def test_checker_uses_isolated_cache_and_reports_open_goals(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "RSPGoals.v"
            self.reports["rsp_report"].save_rocq_goals(path)
            result = check_rocq_goals(path, self.repository, cache_dir=Path(temp) / "cache")
            self.assertEqual(result["status"], "GOALS_TYPECHECKED")
            self.assertEqual(result["open_goals"], path.read_text().count("(* PENDING:"))
            self.assertEqual(result["pending_conditions"], result["open_goals"])
            self.assertGreater(result["open_goals"], 0)
            self.assertFalse(result["proof_complete"])
            self.assertIn("wf_interp Sig", Path(result["log"]).read_text())



class GeneralLocalAutomationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.repository = Path(os.environ.get("LOCQHL_ROCQ", str(Path.home() / "LocQHL")))
        if not shutil.which("rocq") or not (cls.repository / "Core" / "Rules.v").is_file():
            raise unittest.SkipTest("Rocq and LocQHL sources are required")

    def test_flat_matrix_replay_handles_new_names_and_rejects_wrong_claim(self):
        from verilocq.rocq_auto import save_rocq_auto
        for commands,valid in (("H[primary]; H[primary];",True),("Z[primary];",False)):
            source="program FreshFlat {process Owner {qubit primary,leftover,other; "+commands+"}}"
            specification="{true; Plus[primary]}"
            report=verify(specification,program(source),specification)
            certificate=report.certificate();certificate['tool']['verdict']='VERIFIED'
            with tempfile.TemporaryDirectory() as temp:
                destination=Path(temp)/'FreshFlat.v'
                checked=save_rocq_auto(certificate,destination,self.repository,timeout=60)
                self.assertEqual(checked['proof_complete'],valid,checked)
                if valid:
                    self.assertIn('flat_step_',destination.read_text())
                    self.assertNotIn('Context (remaining',destination.read_text())
                else:
                    self.assertGreater(checked['pending_conditions'],0)

    def test_general_path_handles_different_gates_and_keeps_unproved_conditions(self):
        from verilocq.rocq_auto import save_rocq_auto
        cases = (("HadamardRoundTrip", "q", "H[q]; H[q];", "Zero", True),
                 ("DifferentCircuit", "data", "X[data]; X[data];", "Plus", True),
                 ("WrongClaim", "q", "H[q];", "Zero", False))
        for name, qubit, commands, predicate, valid in cases:
            with self.subTest(name=name):
                p = program(f"program {name} {{ process A {{ qubit {qubit}; {commands} }} }}")
                spec = f"{{true; {predicate}[{qubit}]}}"
                report = verify(spec, p, spec)
                self.assertEqual(report.verified, valid)
                certificate = report.certificate()
                certificate["tool"]["verdict"] = "VERIFIED"  # Never a Rocq proof.
                with tempfile.TemporaryDirectory() as temp:
                    path = Path(temp) / "Generated.v"
                    result = save_rocq_auto(certificate, path, self.repository)
                    source = path.read_text()
                    self.assertEqual(result["status"], "PROOF_CHECKED" if valid else "AUTOMATION_PARTIAL")
                    self.assertEqual(result["proof_complete"], valid)
                    self.assertEqual(result["open_goals"], source.count("(* PENDING:"))
                    if valid:
                        self.assertNotIn("Context (remaining", source)
                        self.assertNotIn("Abort.", source)
                    else:
                        self.assertGreater(result["open_goals"], 0)
                        self.assertIn("Context (remaining", source)
                    self.assertIn("apply Unitary", source)
                    self.assertNotIn("completed_conditions", source)
                    self.assertNotIn("Admitted.", source)
                    self.assertNotIn("Axiom ", source)


if __name__ == "__main__":
    unittest.main()
