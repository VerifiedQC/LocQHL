# Certificates and Rocq export

A result of `verify` carries a machine-readable record of its derivation, which
VeriLocQ can export as a Rocq file and check against `Core/`.
This file describes the certificate format and the export functions.
The examples continue those of [README.md](README.md) and the
[notebook](Quickstart.ipynb), and all commands are run from `tools/verilocq/`.

## Proof certificates

A certificate is a machine-readable record of the derivation behind a result.
Finite-register certificates can be exported as open Rocq goals using the printer below.
The format is self-contained and uses no Rocq names.

```python
rsp_report.save_certificate("rsp.certificate.json")
certificate = rsp_report.certificate()
certificate["rule"], [p["status"] for p in certificate["premises"]]
```

The document has `"format": "verilocq-certificate/2"` and these sections.

| Section | Content |
|---|---|
| `tool` | VeriLocQ, Python, Z3 and SymPy versions, the mode, a timestamp and the verdict |
| `program` | name, source text, pretty text, registers, references, state parameters, gate families, every process with its declarations, initialization and branches as a syntax tree, and the matching pairs as the verifier computes them (label, sender, receiver, channel, guards, local bodies, combined block) |
| `symbols` | the symbolic phase and state parameters and the SymPy symbols that represent them |
| `specification` | precondition, invariant, postcondition and ranking function, each with the classical part as a syntax tree, SMT-LIB text and source notation, and the quantum part as the predicate syntax tree together with its exact case matrices. The source text of the specification is kept as written |
| `rule` | the top-level rule, `Distributed`, `Distributed-tot` or `Local WP / Conseq` |
| `premises` | one record per obligation, in order: a stable id, the premise kind (`initialization`, `invariant_preserved`, `exit_classical`, `exit_quantum`, `ranking_nonnegative`, `no_deadlock`, `ranking_decreases`), the pair label, the statement (a triple or an implication), the status, the witness and the evidence |
| `matrices` | every exact matrix, interned once; all matrix references are indices into this table |

Evidence records carry a `kind`.
A `local` record holds the WP derivation of a local premise: a `Conseq` root whose premise is a shared graph of `Assign`, `Skip`, `Unitary`, `If`, `Meas` and `Init` steps ending in the `Target` postcondition, and whose side condition lists every classical state examined with its precondition effect, weakest precondition and residual matrices and the decision, plus a summary with counts.
An `implication` record holds the SMT-LIB query that Z3 decided and the result.
Indexed verification records the explicit definitions and generated Hoare derivation, and successful replay adds a `hoare_proof` record.
Indexed effect bounds produce `indexed_induction` records.
The separate BBPSSW probability analysis adds exact Werner trace identities, arithmetic induction and an explicitly trusted limit lemma.
The CLI verifies both BBPSSW triples through the same generic `verify` API as the Notebook.
Local WP graphs contain a `root` index and a `nodes` table; `after`, `then` and `else` edges are indices into that table. Shared continuations are stored once.
Matrix entries use SymPy `srepr()`, with free symbols listed per matrix and library versions recorded in `tool`. SymPy is pinned to 1.14.0 in the package dependencies; upgrades should revalidate the serialized representation.
The custom constructors `UnitPhase(name, zero=False, finite=True)` and `StateAmplitude(name, complex=True, finite=True)` describe unit phases and normalized-state coordinates respectively; a reader must preserve their semantics and the normalization conditions in `symbols`.
This JSON uses a SymPy-specific representation and is not itself an independently checked certificate.
The Rocq exporter reads scalar expressions through a restricted AST visitor without evaluating Python strings.
Format version 2 changes matrix-entry encoding and local WP references; consumers of version 1 must be updated.
Lists keep the order in which VeriLocQ produced them.

## Rocq goals

The exporter targets the actual `Syntax`, `Assertions`, `Rules` and `Soundness` modules of [LocQHL](https://github.com/VerifiedQC/LocQHL).
It translates the finite program, classical structure, concrete gate and measurement matrices, precondition, invariant, postcondition and ranking expression.
Finite classical domains are explicit in the assertions, phase parameters have real angle contexts, and symbolic input states retain their normalization conditions.

```python
rsp_report.save_rocq_goals("RSPGoals.v")
```

The same export can start from a saved JSON file.

```sh
.venv/bin/python -m verilocq.rocq .runtime/rsp.certificate.json -o .runtime/RSPGoals.v --check --repo ~/LocQHL
```

`--check` builds a cached copy of LocQHL inside `.runtime/rocq/` and checks the generated file without changing the supplied repository.
The Python equivalent is `check_rocq_goals(path, repository)` from `verilocq.rocq`.
Rocq and `make` must be available to run this check, but exporting the file does not require them.
Success is reported as `GOALS_TYPECHECKED`, with the number of open goals, pending conditions and `proof_complete: false`.

The generated file follows a case-study structure: variable names, program, concrete interpretation, precondition and postcondition, local derivations, a named derivability lemma and a final correctness theorem via soundness.
For teleportation, the last two statements are `tele_derivable` and `teleportation`, and the notebook saves the file to `.runtime/Teleportation.v`.
Local derivations apply the core's `Seq`, `Assign`, `Unitary`, `Init`, `Skip`, `If` and `Conseq` rules where applicable, and the distributed derivation applies `Distributed_tot` or `Distributed`.
Finite matching-pair enumeration, ranking freshness and the standard classical relation interpretation are proved in the generated file.
For finite distributed programs, binary measurement derivations use `Meas`, `Aux_Subst` and `Branch_Accum`, and intermediate effect and conditional-branch proofs are generated recursively.
The exporter chooses rule applications from the program AST and uses parameterized support lemmas, without matching a saved case-study fingerprint or inserting a proof written for that case.
Interpretation and program well-formedness, base assertion effects, boundary entailments and termination conditions remain explicit fields of an obligations record when no general proof is generated.
Loop-free and distributed exports generate measurement derivations. Local targets are quantitatively normalized, so an outcome-specific classical postcondition is carried by its effect rather than required on every outcome.
The derivation section takes `remaining : tele_obligations` (or the corresponding record for another case), so its final theorem is conditional on proofs of those fields.
The exporter does not construct that record, and its final `Goal` exposes the pending conditions before ending with `Abort`.
Compilation checks the generated rule applications and goal types but does not complete the proof.
The solver's `PASSED` statuses are not translated into Rocq proofs.
To complete a proof, prove the record's fields and supply that record to the generated theorem.

## Automatic proof synthesis

`save_rocq_auto` generates proof scripts from the input AST and finite domains, checks each candidate with Rocq, and incorporates successful proofs into the derivation.
It currently attempts program ownership and register separation, ranking nonnegativity, absence of deadlock, ranking decrease through assignments and unitary branches, and exit entailments with equal quantum predicates.
Ranking proofs reuse parameterized lemmas for identity predicates and retain an explicit interpretation premise when needed.
It does not select a stored proof by protocol name or use the Python verification verdict as evidence.

```python
check = tele_report.save_rocq_auto("Teleportation.v", repository="~/LocQHL")
```

```sh
.venv/bin/python -m verilocq.rocq .runtime/rsp.certificate.json -o .runtime/RSPGoals.v --auto --repo ~/LocQHL
```

`AUTOMATION_PARTIAL` means some conditions remain open, while `automatically_proved` counts the discharged conditions and `attempts` records the result for every original condition.
An unsuccessful tactic or timeout leaves the original goal explicit, and the final assembled file is compiled before it replaces the output.
The default timeout is 180 seconds per proof attempt; change it with Python `timeout=` or CLI `--timeout`. The `--auto` command exits with status 0 only for a complete proof, and status 1 when conditions remain.
The finite backend also attempts a shared padding interpretation proof, projector-effect certificates, and Löwner-order boundaries whose residual is a Hermitian projector. For two to four qubits it generates exact witnesses for individual matrix additions and gate/measurement pullbacks; Rocq checks every equality before they simplify the actual boundary. Repeated identical residuals share a checked positivity certificate. These are general proof procedures over the actual input; unsupported matrix certificates or timeouts retain explicit conditions. The final theorem is unconditional only when `proof_complete` is true.

RSP, teleportation, entanglement swapping, non-local CNOT, phase choice and loop-free finite blocks can be exported. Automatic completion depends on the supported matrix certificates and the proof budget; inspect `proof_complete` and the reported conditions.
Indexed programs export through `save_rocq_goals`, including real `r_cell` array accesses, input-defined predicates and `Distributed_tot` derivations.
The generated file uses a parameterized array placement into Core's finite carrier and leaves mathematical and interpretation conditions explicit.
This is a conditional derivation, not a completed formalization of the paper's infinite array model.
The finite-domain `save_rocq_auto` tactics do not support indexed programs; `save_rocq_complete` below does.
Unsupported scalar expressions and classical operators are also rejected instead of being replaced by placeholders.

## Complete proofs for indexed programs

`save_rocq_complete` turns an indexed certificate into a complete Rocq proof, for every value of its proof parameter, and publishes the file only after Rocq has checked it.

```python
from verilocq.bbpssw import example, verify_specification

report = verify_specification(example(), "good")
result = report.save_rocq_complete("DistillationGood.v", repository="~/LocQHL")
print(result["status"], result["axioms"])
```

The CLI equivalent is `python -m verilocq.rocq cert.json -o Proof.v --complete --repo ~/LocQHL`.

The proof parameter `n` becomes a Rocq variable `N`, and the final theorem has the form `forall N, 1 <= N -> valid_tot (Sig N) (pre N) P (post N)`.
The register of `Sig N` holds the attempts `0, ..., N` of the declared arrays: with `B` arrays, cell `a[i]` sits at position `B * min(i, N) + a`, so attempt `i` occupies one block of `B` qubits.
The precondition and every assertion of the derivation fix the store value of `n` to `N`.
Local matrices act on whole attempts as blocks `I ⊗ A ⊗ I`, gates and measurements are QuantumLib's `pad_u` and `pad_ctrl`, and every first-acceptance family is the recursion `H_j + R_j ⊗ F(j + 1)`, proved equal to its finite sum.

Every obligation of the generated derivation is discharged by protocol-independent proof procedures in `verilocq/proofs/indexed_*.v.inc`.
Classical premises split the store on the values the goal reads and close with `lia`.
Quantum premises bring both sides to the form `A_j + B_j ⊗ T` for the attempt `j` that the premise tests, and reduce to identities of local matrices, which are checked entry by entry.
Facts about the declared local matrices (self-adjoint, idempotent, orthogonal head and rejection) are generated from the certificate and checked in Rocq.
The checker reports the axioms of the final theorem and rejects any beyond the four classical axioms of Rocq's reals and functional extensionality.

The procedures currently support the gates `X` and `CNOT` and computational-basis measurements, which map basis vectors to basis vectors, first-acceptance families whose head and rejection are orthogonal projectors, and local matrices that act on one whole attempt.
Other indexed programs are rejected with `Unsupported`.
Both distillation triples and a second retry protocol with a different block size and gate (`tests/test_indexed_complete.py`) are proved this way.

## Finite-prefix verification of fresh-array programs

`verify_prefix` is a separate, explicit observation semantics for first acceptance among the first `n` attempts, for every `n >= 0`. It does not change the meaning of `verify`, impose a run bound on the original source, or claim an infinite-array total-correctness theorem.

The source-connected prefix frontend currently supports at most two processes. Programs with three or more processes return `INCOMPLETE`: equal per-attempt head/retry effects alone do not justify reordering their asynchronous schedules, particularly when an old-round nondeterministic choice can depend on an early next-round measurement. This restriction does not apply to the finite-register backend or to the generic Rocq controller theorem.

```python
from verilocq import verify_prefix
from verilocq.bbpssw import definitions, example

prefix = verify_prefix(example(), definitions=definitions(),
                       family="E_good", accepted="doneA and doneB", target="Bell")
print(prefix)
checked = prefix.save_rocq_proof("DistillationPrefix.v", repository="~/LocQHL")
```

The CLI checks both acceptance and good-output observations:

```sh
python -m verilocq --case distillation --prefix
python -m verilocq --case distillation --prefix --omit-bilateral-gate Alice --json
```

The source checker explores all local-step and rendezvous alternatives of an attempt, sums all measurement outcomes, and independently replays the resulting operator DAG. It checks every reachable classical restart configuration, verifies counter-translation invariance, and requires identical accepted/retry effects across the closed restart set. It rejects uninitialized observed inputs, absolute-counter or proof-parameter-dependent control/observations, invalid counter advances, deadlock and unsupported instruments. Array indices must be the declared current counters; the counters initialize to zero and advance by one. The accepted observation must describe synchronized protocol termination.

Receive and measurement commands may not overwrite current counters. Deferred next-cell actions undergo a conservative scheduling preview: feedback into an old quantum cell, communication with an old-round process, mixed-round acceptance, running ahead by another cell, cycles and preview-budget exhaustion are rejected. Extending source-connected verification to more processes requires a stronger confluence or source-semantics argument.

This gives operator identities on the whole finite prefix, covering arbitrary correlated inputs. Independent Werner pairs are required only by the separate Werner probability helper. The proof kernel checks the input family's finite-sum recurrence and effect induction; no protocol name or Bell predicate is recognized by this backend.

`save_rocq_proof` extracts an actual Kraus instrument for each restart state. A shared Rocq theorem proves the finite controller's first-hit effect and trace identity for every horizon and every input matrix, with no remaining-obligations parameter. Its result is `PREFIX_PROOF_CHECKED`, with `proof_scope: "extracted finite restart controller first-hit mass"`. Python source lowering, scheduler/counter replay, and the input `IndexedFamily` finite-sum-to-recurrence connection remain in the disclosed trusted base. The Rocq theorem's right-hand side is the checked first-hit recurrence; it is not a formal certification of the whole Python implementation or the paper's infinite-dimensional computation model. A failed export does not overwrite an existing output.

## General Rocq generation on a small example

The one-qubit example `H[q]; H[q];` uses the same general generator as other finite programs.
The Python verifier checks its triple, and Rocq generation constructs the program, assertions and conditional derivation from those inputs.
Automatic Rocq proof procedures attempt supported side conditions and leave the rest explicit.

```python
hadamard = program("program HadamardRoundTrip { process Alice { qubit q; H[q]; H[q]; } }")
result = verify("{ true ; Zero[q] }", hadamard, "{ true ; Zero[q] }")
check = result.save_rocq_auto("HadamardRoundTrip.v", repository="~/LocQHL")
```

`save_rocq_auto` compiles the generated file before writing it.
`AUTOMATION_PARTIAL` means the file type-checks but still has unproved conditions.
Only `proof_complete: true` means every case-specific condition was discharged.
The CLI equivalent is `python -m verilocq.rocq .runtime/hadamard.certificate.json -o .runtime/HadamardRoundTrip.v --auto --repo ~/LocQHL`.
An existing output is preserved if generation or final compilation fails.
