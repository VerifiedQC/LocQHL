# LocQHL

[![CI](https://github.com/VerifiedQC/LocQHL/actions/workflows/ci.yml/badge.svg)](https://github.com/VerifiedQC/LocQHL/actions/workflows/ci.yml)
[![VeriLocQ](https://github.com/VerifiedQC/LocQHL/actions/workflows/verilocq.yml/badge.svg)](https://github.com/VerifiedQC/LocQHL/actions/workflows/verilocq.yml)
[![arXiv](https://img.shields.io/badge/arXiv-2612.30042-b31b1b.svg)](https://arxiv.org/abs/2612.30042)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Rocq](https://img.shields.io/badge/Rocq-9.2-orange.svg)](https://rocq-prover.org/)

LocQHL is a Hoare-style program logic for **LOCC** (Local Operations and
Classical Communication) quantum protocols.  This repository contains its
mechanization in the [Rocq Prover](https://rocq-prover.org/) and the automated
verifier VeriLocQ.

It accompanies the paper
[*A Framework for Compositional Verification of LOCC Quantum Protocols*](https://arxiv.org/abs/2612.30042)
by Le Chang, Kevin Ye, Junyi Liu, Xiaodi Wu, Mingsheng Ying and Runzhou Tao.
The theorem, figure, section and table numbers below are the paper's.

| Folder | Contents |
| --- | --- |
| [`Core/`](Core/) | the language, its operational semantics, the assertion language and the proof system, with the proofs of soundness, scheduler independence and relative completeness |
| [`CaseStudies/`](CaseStudies/) | the six case studies of the paper, each derived in the mechanized proof system |
| [`tools/verilocq/`](tools/verilocq/) | VeriLocQ, the automated verifier for LocQHL triples (Python, with Z3 and SymPy), which exports its derivations as Rocq proofs checked against `Core/` |
| [`third_party/QuantumLib/`](third_party/QuantumLib/) | a vendored copy of [QuantumLib](https://github.com/inQWIRE/QuantumLib) |

## Main results

**Soundness** (Theorem 5.1, [`Core/Soundness.v`](Core/Soundness.v)): every
triple derivable in the proof system is valid.

```coq
Theorem soundness_tot :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ ->
    forall (Γ Δ : assertion dim) (P : program),
      well_formed P -> separated Σ P ->
      Σ ⊢ Tot {{ Γ }} P {{ Δ }} ->
      Σ ⊨ₜ {{ Γ }} P {{ Δ }}.
```

`Σ ⊢ Tot` is derivability for total correctness in the proof system of Fig. 4,
and `⊨ₜ` is validity as in Definition 4.1.  `soundness_par` is the same
statement for partial correctness.

**Scheduler independence** (Lemma 5.3,
[`Core/SchedulerIndependence.v`](Core/SchedulerIndependence.v)): for a program
with compatible branches, all computations from the same input have the same
terminated part.

```coq
Theorem scheduler_independence_prog :
  forall dim (Σ : interp dim) (P : program),
    wf_interp Σ -> well_formed P -> separated Σ P ->
    compatible_branches Σ P -> branch_positions Σ P ->
    forall s (ρ : qstate dim) π π',
      qstate_ok ρ -> computation Σ P (s, ρ) π -> computation Σ P (s, ρ) π' ->
      same_terminated π π'.
```

**Relative completeness** (Theorem 5.4,
[`Core/Completeness.v`](Core/Completeness.v)): for a program with compatible
branches, every valid partial-correctness triple is derivable.

```coq
Theorem relative_completeness :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ -> fixed_outcomes Σ ->
    forall (Γ Δ : assertion dim) (P : program),
      well_formed P -> separated Σ P -> compatible_branches Σ P ->
      wf_assertion Σ Γ -> wf_assertion Σ Δ ->
      expressive_ii Σ P Δ ->
      Σ ⊨ₚ {{ Γ }} P {{ Δ }} ->
      Σ ⊢ Par {{ Γ }} P {{ Δ }}.
```

`expressive_ii` is clause (ii) of the expressiveness conditions of Section 5.5
for this P and Δ.

**Case studies.**  Each one derives its total-correctness triple in the proof
system and obtains the valid triple from Theorem 5.1.

| Paper | Protocol | Rocq theorem | File |
| --- | --- | --- | --- |
| Theorem 6.1 | teleportation | `teleportation` | `CaseStudies/Teleportation.v` |
| Theorem 6.2 | entanglement swapping | `entanglement_swapping` | `CaseStudies/EntanglementSwapping.v` |
| Theorem 6.3 | entanglement distillation, for every number of attempts n ≥ 1 | `distillation_pass`, `distillation_good` | `CaseStudies/Distillation.v`, `CaseStudies/DistillGood.v` |
| Theorem C.1 | non-local CNOT | `nonlocal_cnot` | `CaseStudies/NonlocalCNOT.v` |
| Theorem C.3 | remote state preparation | `remote_state_preparation` | `CaseStudies/RSP.v` |
| Theorem C.4 | phase choice | `phase_choice_correct` | `CaseStudies/PhaseChoice.v` |

No proof is admitted.  `Print Assumptions` on the main theorems lists only the
classical axioms of Rocq's real numbers (`classic`, `sig_not_dec`,
`sig_forall_dec`) and functional extensionality.

[`Core/Main.v`](Core/Main.v) restates the results of Sections 3 and 5 under
the paper's numbering and is the file to read first.
[`ARCHITECTURE.md`](ARCHITECTURE.md) describes every file and lists the points
where the mechanized statements differ from the paper's text.

## Building

The mechanization requires the Rocq Prover 9.2 and nothing else.  QuantumLib is
vendored and compiled as part of the project.

```sh
make -j4        # QuantumLib, then Core/ and CaseStudies/
```

The build takes about 11 minutes on a laptop.  A Docker image with the same
toolchain builds the project from a clean copy:

```sh
docker build -t locqhl .
docker run --rm locqhl
```

## VeriLocQ

VeriLocQ takes a protocol, its precondition and postcondition and a loop
invariant, and checks the LocQHL triple automatically.  It needs Python 3.11
or later.

```sh
cd tools/verilocq
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-lock.txt
.venv/bin/python -m pip install --no-deps -e .
.venv/bin/python -m verilocq --case all      # verifies the six case studies
```

[`tools/verilocq/README.md`](tools/verilocq/README.md) explains how to write a
protocol and its specification, and
[`Quickstart.ipynb`](tools/verilocq/Quickstart.ipynb) walks through every case
study.

## Reproducing the paper's results

```sh
make -j4                              # checks every theorem above
bash scripts/check-admits.sh          # reports 0 admitted proofs
bash scripts/check-assumptions.sh     # prints the axioms behind the theorems of Core/Soundness.v
bash scripts/line-counts.sh           # Table 1

cd tools/verilocq                     # after the installation above
.venv/bin/python scripts/benchmark.py --runs 3      # Table 2, about 3 minutes
LOCQHL_ROCQ="$(cd ../.. && pwd)" .venv/bin/python -m unittest discover -s tests -v
```

The last command exports the derivations of VeriLocQ as Rocq proofs and checks
them against `Core/`.  It runs 247 tests in about 14 minutes.
[`REPRODUCING.md`](REPRODUCING.md) explains the output of each command and how
it corresponds to the tables.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
The vendored [QuantumLib](https://github.com/inQWIRE/QuantumLib) under
`third_party/` retains its own license.

## Citation

If you use LocQHL or VeriLocQ in your research, please cite the paper,
[A Framework for Compositional Verification of LOCC Quantum Protocols](https://arxiv.org/abs/2612.30042).
A machine-readable [`CITATION.cff`](CITATION.cff) is provided.

```bibtex
@article{chang2026locqhl,
  title         = {A Framework for Compositional Verification of {LOCC} Quantum Protocols},
  author        = {Chang, Le and Ye, Kevin and Liu, Junyi and Wu, Xiaodi and
                   Ying, Mingsheng and Tao, Runzhou},
  year          = {2026},
  eprint        = {2612.30042},
  archivePrefix = {arXiv},
  primaryClass  = {quant-ph},
  journal       = {arXiv preprint arXiv:2612.30042}
}
```
