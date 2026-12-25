# Reproducing the paper's results

The commands are run from the repository root unless a step says otherwise.
The build needs the Rocq Prover 9.2, and VeriLocQ needs Python 3.11 or later.

## The theorems (Sections 5 and 6, Appendix C)

```sh
make -j4
bash scripts/check-admits.sh
bash scripts/check-assumptions.sh
```

`make` compiles every file listed under [Main results](README.md#main-results), so
a build without errors checks all of them.  `check-admits.sh` ends with
`OK: admit gate passed.` and reports 0 admitted proofs.
`check-assumptions.sh` runs `Print Assumptions` on the theorems of
`Core/Soundness.v` and lists four axioms: `classic`, `sig_not_dec`,
`sig_forall_dec` and `functional_extensionality_dep`.  It takes another file
of `Core/` as its argument, for example
`bash scripts/check-assumptions.sh Completeness`.

## Table 1 (size of the mechanization)

```sh
bash scripts/line-counts.sh
```

The script prints the line count of every row of Table 1 and the files each
row consists of.  The totals are 11816 lines for the logic and 9690 lines for
the case studies.

## Table 2 (verification results of VeriLocQ)

```sh
cd tools/verilocq
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-lock.txt
.venv/bin/python -m pip install --no-deps -e .
.venv/bin/python scripts/benchmark.py --runs 3
```

`requirements-lock.txt` pins the versions used in the paper (Z3 5.3.3 and
SymPy 1.14.0).  The benchmark verifies every protocol of Table 2 three times
and takes about 3 minutes.  It prints one row per protocol with the
columns of the table: `prem` is Premises, `ann` is Annot., `queries` is Z3
queries, and `z3`, `sympy` and `total` are the three times in seconds.  The
second block of the output gives `program_lines`, the Program column.  The
line counts, the premises and the Z3 queries are the same on every machine.
The times depend on the machine, and the paper's were measured on an Apple
M4 Pro with 24 GB of memory.  The last block lists the nine incorrect variants
of the case studies, each with the status `NOT_VERIFIED` and its time.  The
two variants of distillation are checked against both specifications, which
gives eleven rows.

## The Rocq proofs exported by VeriLocQ

```sh
cd tools/verilocq
LOCQHL_ROCQ="$(cd ../.. && pwd)" .venv/bin/python -m unittest discover -s tests -v
```

The test suite verifies every case study, exports the derivations as Rocq
files and checks them with Rocq against `Core/`.  It needs the build of the
first step and `rocq` on the path, runs 247 tests in about 14 minutes and ends
with `OK`.  Without `LOCQHL_ROCQ` the tests look for the repository at
`~/LocQHL` and skip the Rocq checks when it is not there.

## Docker

```sh
docker build -t locqhl .      # official rocq/rocq-prover:9.2 image, then `make`
docker run --rm locqhl        # runs scripts/check-admits.sh
```

The image builds the mechanization from a clean copy with the same toolchain.
It is published for linux/amd64.  On an arm64 host such as an Apple silicon
laptop it runs under emulation, and the build takes about 70 minutes.

## Scripts

| Script | Purpose |
| --- | --- |
| `scripts/check-admits.sh` | counts `Admitted.` and the `admit` tactic in `Core/` and `CaseStudies/` and fails when there is any |
| `scripts/check-assumptions.sh` | `Print Assumptions` on the theorems of a file of `Core/`: prints the axioms they depend on |
| `scripts/line-counts.sh` | the line counts of Table 1 |
| `scripts/manifest.sh` | lists every definition and lemma of `Core/` with its file, line and proof status |
