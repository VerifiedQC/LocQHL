# VeriLocQ design notes

How VeriLocQ generates and decides proof obligations. Usage is described in [README.md](README.md).

## Frontend

The main interface is `program` and Hoare-ordered `verify`; `assertion` constructs reusable assertion pairs.
The earlier keyword spelling of `verify` remains available for compatibility.
The source parser lowers these definitions to internal typed command objects, solver expressions,
and exact quantum effects. Parsing does not evaluate Python code. Every compiled effect is checked to satisfy `0 <= A <= I`.
The older `Program` / `Process` / `Branch` constructors remain available for backend tests and advanced integrations.

The unbounded example uses the same three-argument `verify` interface, with
`E_pass(0,n)` or `E_good(0,n)` in the precondition and the corresponding paper postcondition.
It generates indexed tensor proofs for the supported first-acceptance definitions. Unsupported quantum specifications are rejected;
the requested classical postcondition is proved from acceptance rather than discarded.

## Case-study backends

The five fixed-register protocols use the same distributed verifier; RSP additionally uses universal unit-phase algebra.
Indexed programs use explicit definitions and the shared Hoare rule generator.
The Rocq goal exporter produces conditional derivations with independently checkable rules and explicit open mathematical premises.
The finite automatic exporter attempts to discharge those premises; only a fully closed, recompiled theorem reports `PROOF_CHECKED`.
The `H; H` example uses the same general export and automatic proof procedures as other finite programs.
There is no whole-program proof template for that example.
A successful Rocq compilation with remaining obligations is reported as `AUTOMATION_PARTIAL`, not as a complete proof.
Finite distributed exports reconstruct binary measurement derivations with `Meas`, `Aux_Subst` and `Branch_Accum`, and recursively prove intermediate effect and conditional-branch conditions.
The goal exporter follows the program AST and instantiates parameterized support lemmas.
It does not select case-specific proofs by a protocol name or an emitted-source fingerprint.
Conditions outside the implemented general proof procedures remain explicit goals.
`rocq_auto.py` generates candidate proof scripts from finite domains, process and channel lists, matching pairs, guards and ranking expressions.
It checks every candidate in an isolated Rocq compilation before using the resulting lemma to discharge a record field.
Successful lemmas are assembled with the remaining conditions, and the entire file is checked again before publication.
The arithmetic procedures enumerate declared values and simplify the actual formulas, while quantum identity preservation uses parameterized substitution, conditional and unitary lemmas.
Proof attempts have a timeout, and failure is recorded without assuming the goal or accepting the Python verifier's verdict.

## Finite-fragment method

The program itself is our typed Python AST: `Assign`, `Gate`, `Measure`, `If`, `Process`, and so on.
Only classical expressions and conditions are Z3 expressions. Quantum predicates are exact SymPy
matrices selected by finite classical cases, with declared symbolic unit phases when applicable.
Declared normalized state parameters also remain symbolic.
There is no translation of an entire quantum program into one Z3 theorem.

For a loop-free block, construct an executable backward weakest-precondition tree:

- Assign: substitute the expression into the classical state used by the remaining predicate.
- Unitary: `W = U† Q U`.
- Meas: `W = sum_m M_m† Q(sigma[x <- m]) M_m`.
- Init: use the reset channel's two Kraus pullbacks.
- If: choose the branch predicate according to the input classical condition.
- Seq: compose these transformers in reverse command order.

The tree used to render the explanation is the one evaluated by the verification check.
An independent forward Kraus interpreter remains for channel audits and single-attempt
calculation, and cross-checking the WP implementation. The two calculations satisfy:

`wp(L, post)(sigma) = sum_r K_r† post(sigma_r) K_r`.

An assertion's matrix is zero when its classical condition is false. The tool checks `pre <= wp` for every relevant classical input. Measurement paths are not normalized, so probability weights are retained.

Z3 exhaustively enumerates relevant finite classical values and proves classical implications.
It does not prove the quantum operator inequalities: exact Hermitian projector identities and Schur complements check
`wp - pre >= 0`. Variables are projected out only when backward data dependence shows that they
cannot influence the check. No numerical eigenvalue tolerance can cause acceptance.
Calculation budgets include a WP depth/nesting limit of 256; exceeding it yields `INCOMPLETE`,
not an unhandled Python recursion failure. Report case counts count completed operator comparisons,
not inputs for which the WP calculation itself was cut short.

The distributed verifier generates the paper's initialization, matching communication and invariant-preservation obligations, then checks the exit postcondition. An optional nonnegative integer ranking function adds strict decrease and absence-of-deadlock obligations for total correctness. Without it, the result covers partial correctness only.

The trace identifies the `Distributed`/`Distributed-tot` premises and the exit `Conseq` check.
Local labels such as `Unitary`, `Meas`, `Assign`, `If`, `Seq`, and `Branch-Accum` identify the paper
counterparts of the semantic transformations. The trace does not claim a serialized syntactic
derivation: fresh-outcome handling and accumulation are implemented as the displayed semantic sum.
In particular, intermediate W predicates are operator-valued assertions, not physical execution states.

Classical variables and quantum registers have disjoint process ownership. Classical communication is synchronous. Reference qubits used by Choi specifications are read-only. Each matching pair is checked in one canonical process order, using the paper's independent-step commutation argument.

### Arbitrary normalized input states

`state psi;` declares a specification parameter corresponding to the Rocq hypotheses `psi : Vector 2`, `WF_Matrix psi` and `psi† * psi = I 1`.
The predicate `rho(psi)[q]` denotes `psi * psi†` on register `q` and identity on other registers.
The parameter is not a qubit, cannot be assigned or used in classical guards, and is retained in the typed program representation and the Rocq goal export.

Internally, `psi` is represented, up to global phase, by `cos(theta)|0> + z*sin(theta)|1>`, with an arbitrary real `theta` and a formal unit phase `z` satisfying `conjugate(z)=1/z`.
The Rocq goal exporter uses real parameters `theta_psi` and `phi_psi` with `z = Cexp phi_psi` for this representation.
For `state psi[2];`, it exports four complex amplitudes and an explicit normalization hypothesis instead.
This representation covers every normalized one-qubit projector, including both computational-basis states, without dividing by either amplitude.
The angle and phase stay symbolic throughout successful verification.
Exact Hermitian idempotence, `P†=P` and `P*P=P`, supplies a positivity certificate when a symbolic projector cannot be handled by a strictly positive Schur pivot.
Effects with state parameters must also have finite entries for every parameter value.

If a symbolic inequality cannot be decided, exact instantiated states may provide a counterexample.
Passing any number of such instances never establishes verification, and an undecided inequality remains `INCOMPLETE` if no counterexample is found.
Teleportation uses the same three-qubit `rho_psi tensor Bell` to `I tensor I tensor rho_psi` specification as `CaseStudies/Teleportation.v`.
`state psi[2];` declares an arbitrary normalized joint vector on two qubits, corresponding to `psi : Vector 4` with the same well-formedness and normalization hypotheses.
Its four complex amplitudes stay symbolic, with `sum_i a_i*conjugate(a_i)=1` as the only relation.
Polynomial equalities are reduced modulo this normalization equation by exact Groebner reduction, without assuming any amplitude is nonzero or that the two qubits are separable.
Non-local CNOT uses four protocol qubits and the paper's `Bell[A,B] * rho(psi)[C,T]` to `CNOT[C,T] * rho(psi)[C,T]` specification.
`CaseStudies/NonlocalCNOT.v` states the same specification.

### Correspondence with the paper

The case-study programs, specifications, invariant formulas and ranking functions were checked against the paper.
Omitted `else skip` branches, explicit `skip` commands, ASCII register names and bit-domain conjuncts already supplied by declarations do not change the programs or assertions.

| Case | Paper source | Input and target | Ranking function |
|---|---|---|---|
| Teleportation | Section 6.1 and Appendix B.1 | arbitrary `psi[A1]` with Bell resource to `psi[B]` | `2-[dAz]-[dAx]` |
| Entanglement swapping | Section 6.2 and Appendix B.2 | two initial Bell pairs to `Bell[A,B]` | `2-[dCA]-[dCB]` |
| Distillation | Section 6.3 and Appendix B.3 | both first-acceptance effects to acceptance or acceptance with the retained Bell pair | `2*(n-kA)-[sentA]-[recvA]` |
| Non-local CNOT | Appendix C.1 | arbitrary joint `psi[C,T]` with Bell resource to `CNOT[C,T]*psi[C,T]` | `2-[dA]-[dB]` |
| Remote state preparation | Appendix C.2 | Bell resource to the equatorial state, with `0<=alpha<2*pi` preserved | `1-[d]` |
| PhaseChoice | Appendix C.3 | Bell resource to `U(s)[B]*Bell[A,B]`, with the paper's exact `9/10` and `7/10` cases | `1-[a]` |

Read-only phase-domain assertions are retained in the public specifications.
Their Boolean domain consequences are checked by SMT under `0<=alpha<2*pi` and the positivity of pi before finite classical verification.
The quantum backend checks every unit phase, covering the whole declared angle domain.
It rejects narrower angle-dependent restrictions, which cannot be justified by treating the real angle and its unit-phase symbol independently.

Supplemental order checks execute both complete message orders for the finite examples. The teleportation channel audit also enumerates all relevant initial classical values; it never silently fixes a relevant scratch bit.

## The retry loop and its array index

Distillation is a guarded loop. `kA`/`kB` are attempt counters: `a_c[kA]` names the current control qubit,
and `a_t[kA]` its target qubit. A rejection increments the counters and consumes fresh cells;
acceptance sets completion flags so the guards become false. Array indexing identifies fresh quantum data and does not impose a loop bound.

## Indexed quantum proofs

`verilocq/indexed.py` represents local effects at symbolic indices, identity/zero intervals,
tensor products, finite sums/products, family definitions and local Kraus pullbacks as typed terms.
Tensor factors must occupy adjacent disjoint intervals. Sum binders are scoped and index
substitution avoids capture. Integer side conditions are discharged by SMT.

The proof generator and replay checker are separate. Equality proof objects use `Definition`,
`Sum-Empty`, `Sum-Head`, `Product-Empty`, `Product-Head`, `Sum-Factor`, `Identity-Split`,
`Tensor-Linearity`, `Frame`, `Branch-Accum`, congruence and transitivity. The checker validates
every rule's endpoints and side conditions. Local equalities use exact matrix coefficients.
There is no BBPSSW, Bell-state or first-acceptance axiom in the kernel.

The current generator recognizes the first-hit finite-sum form and derives its recurrence from
that definition. Interval induction proves `0 <= E(k,n) <= I`: the empty interval is zero;
the step uses the strictly smaller suffix and checks both positivity decompositions.
The checker grants the suffix hypothesis only inside that induction step. It does not enumerate `n`.

`Frame` lifts each actual local Kraus pullback to an arbitrary suffix. `Branch-Accum` sums
the branches and the derived recurrence identifies the result with the indexed precondition.
This is an operator proof on the whole register interval, including correlated inputs;
no global `4n`-qubit matrix or product-input assumption is needed.

The kernel works with other local dimensions and exact effects. Tests include a two-dimensional
repeat-until-success instrument and nonprojective effects, independent of the BBPSSW example.
The Python kernel, tensor/positivity/induction rules, exact matrix engine and SMT solver remain
trusted implementation components; these proof objects are not Rocq certificates.

## Indexed source programs

`verilocq/indexed_program.py` lowers the supplied program with an explicit `IndexedDefinitions` environment and constructs a proof through `hoare.prove_distributed`.
Natural counters are unbounded, and proof parameters are read-only and unavailable to executable commands.
Definitions specify the register factor order, counter mapping, local matrices, indexed families and predicate macros.
Verification preserves the supplied precondition, invariant, postcondition and rank.
The replay checker verifies the generated proof's boundaries, initialization, actual communication pairs, local quantum pullbacks, rank and deadlock conditions.
No verification branch selects BBPSSW by program name, process names or predicate names.

The BBPSSW example's input is `verilocq/programs/bbpssw.locq` and its explicit specifications are in `verilocq/bbpssw.py`.
Both the CLI and Notebook submit those inputs to generic verification.
Its tensor recurrence is derived from the supplied finite sum by checked sum splitting, product splitting, factoring and definition folding.
The operator bounds and circuit pullback remain separate replayed proofs.
The example establishes first-acceptance precondition mass, not termination for every possible resource state.
Inputs outside that mass may retry forever.
The additional probability and fidelity formulas assume independent Werner resource pairs.

## Paper-rule Hoare proofs

The executable loop, fresh arrays and the two first-acceptance specifications agree with the paper.
The generated distributed proof uses the paper's invariant `theta and kA<n` and its bound function.
The Notebook explicitly writes `theta and kA<n`, matching the paper.
The generic frontend preserves the supplied invariant and postcondition.

`verilocq/hoare.py` constructs and replays the local and distributed judgments. `Assign` substitutes
into both assertion parts; `Unitary` constructs the source gate's predicate pullback; `Meas` introduces
a fresh typed logical outcome and records its equality with the measurement variable. `Aux-Subst`
instantiates that outcome, and `Branch-Accum` checks outcome exclusion and predicate bounds before
accumulating. `Seq`, `If`, `Assert-Eq`, and `Conseq` check their actual intermediate assertions.

`Distributed-tot` requires initialization, invariant preservation for every actual matching pair,
and a ranking triple for every pair with a fresh logical integer. It also checks nonnegative rank,
absence of deadlock, and the exact invariant/TERM conclusion. A final `Conseq` establishes the
requested postcondition. An omitted, duplicated, unrelated or malformed proof cannot establish verification.

Quantum consequence conditions are checked by exact local operator algebra on symbolic register
intervals, with the replayed indexed recurrences. The operator basis retains the identity explicitly,
so measuring unused registers does not require constructing a global matrix. Classical conditions
are checked by SMT with declared symbol types. Cache keys retain typed Z3 ASTs rather than relying
on their printed text; local definitions may not change during proof replay.

The frontend accepts explicit indexed definitions within the implemented array and gate fragment.
It does not discover arbitrary invariants or prove every indexed program.
`E_pass`, `E_good`, `K_pass`, and `K_good` are example-defined families and macros, not built-in verification rules.
The indexed algebra API is available in `verilocq.indexed` and definition environments in `verilocq.indexed_program`.
The proof rule engine and indexed algebra kernel are Python implementations.
Exported Rocq derivations still require their separately listed side conditions to be discharged.
The finite-register examples retain their semantic-WP backend.
Expand the report to see the generated Hoare proof trees and intermediate predicates.

## Probability and fidelity bounds

The separate `verilocq.bbpssw.bounds(distill_good, fidelity="4/5", attempts=5)` helper computes the example-specific consequences for independent Werner inputs.
It rechecks both required triples on the supplied program through generic verification using the canonical BBPSSW specification and factor order.
An unrelated successful triple or a redefined predicate cannot establish these bounds.
The evidence includes one-attempt Werner traces, the zero-horizon base case, both geometric recurrences,
probability-range induction, `0<1-p<1`, and `g/p>F`. The limiting step applies the explicitly identified
trusted real-analysis lemma `q^n -> 0` for `0<q<1`; it is not a numerical limit experiment.
Failed or incomplete triples cannot export a verified bound.

## Scope and trust

The finite engine supports finite Boolean/integer domains, at most six total fixed qubits including references, H/X/Z/CNOT, read-only symbolic phase rotations R(alpha), exact finite one-qubit gate families,
computational-basis measurement, reset, local sequential/conditional blocks, and guarded synchronous classical communication. A value escaping its declared finite domain causes an incomplete check rather than wrapping or truncation.

Read-only angle parameters are interpreted as formal unit phases with conjugate(z)=1/z. Exact Hermitian Schur complements
can prove suitable phase-dependent inequalities; undecidable signs never count as successful proofs.
This is not arbitrary real-valued classical computation: phase parameters cannot be assigned or used in classical guards.

The indexed frontend requires `IndexedDefinitions` specifying the array factor order, local counters, proof parameters, exact matrices, families and predicate macros.
It has no built-in process names, acceptance condition or Bell target.
The current array-access fragment uses each array at its declared current natural counter.
Family induction automation currently handles first-acceptance sums/products and returns incomplete for unsupported definitions.
The generated derivation is retained even when replay cannot discharge a side condition.
The Rocq exporter translates array cells, exact local matrices and finite indexed sums/products using a shared operator library.
Core uses a finite carrier, so array placement and interpretation premises remain explicit and do not establish an infinite-array theorem. General continuously parameterized gate families beyond the
supported phase algebra, general symbolic matrix inequalities, invariant synthesis and arbitrary Python verification remain outside the current implementation. Finite distributed proofs use the same automatic procedures as fresh programs, and are complete only when every condition is discharged and the assembled theorem compiles without a remaining-obligations parameter.

The trusted base includes this Python implementation, SymPy, Z3 and Python itself. Exact calculations do not mean the implementation has been formally certified.

## Source files

- `verilocq/syntax.py`: input language, typing, ownership and data dependencies.
- `verilocq/frontend.py`: paper-style source parser, cq-assertion notation, and public verification API.
- `verilocq/quantum.py`: exact effects, tensor embedding and positivity.
- `verilocq/indexed.py`: indexed operator terms, proof generation and rule replay.
- `verilocq/hoare.py`: paper-rule Hoare trees, typed consequence checking and Distributed-tot replay.
- `verilocq/verifier.py`: local weakest preconditions, distributed checks and plain reports.
- `verilocq/derivation.py`: executable WP trees, recorded operator evidence, and expandable derivation views.
- `verilocq/examples.py`: internal regression examples and supplemental order audits; Notebook definitions do not call these factories.
- `verilocq/indexed_program.py`: generic indexed source verification and explicit predicate definitions.
- `verilocq/bbpssw.py`: BBPSSW example specifications and separate Werner probability analysis.
- `verilocq/programs/bbpssw.locq`: BBPSSW source input for the CLI.
- `verilocq/pretty.py`: readable rendering of actual program objects.
- `tests/`: positive cases, deliberate mutations, input validation and regressions.
- `scripts/build_notebook.py`: regenerate the walkthrough and clear old outputs.
- `scripts/execute_notebook.py`: execute it and save outputs.

## Source-connected finite-prefix backend

The source frontend supports **at most two processes**, counting purely classical processes as well; three or more return `INCOMPLETE` and cannot produce a source-connected proof. This limit does not constrain the ordinary finite backend or the generic Rocq finite-controller theorem. With three processes, a scheduler can observe an early next-cell measurement and use it to choose between conflicting old communications, even behind an explicit message barrier. Equality of isolated attempt effects does not justify exchanging these actions. Extending source-connected prefix verification to such programs requires a stronger source-semantic or confluence argument. The restriction and all source homogeneity checks are checked again during proof replay before export.

`prefix.py` supplies the explicit `verify_prefix` API. A source configuration contains the actual classical store and each process's residual local block. Its step relation includes every local-step scheduler choice and every matching rendezvous. Measurement branches are summed; scheduler alternatives must have identical accepted and retry effects. A second pass replays the operator DAG against the original source transition relation and checks coverage. Counter translation is checked syntactically, and every reachable normalized restart configuration is closed and checked. Initialization must dominate all classical reads and current-counter quantum accesses, including the accepting observation. Proof parameters and absolute counters cannot silently be fixed to sample values.

The generic `prefix.v.inc` finite-controller theorem covers instruments that differ across classical restart states, provided their actual head/retry effects coincide. `save_rocq_proof` supplies concrete instruments extracted from the replayed source graph and proves every interpretation, closure and matrix premise before producing the closed horizon/input-matrix theorem. The theorem is about the extracted finite controller; source lowering/replay and the indexed input finite-sum recurrence are explicitly Python-checked connections. This backend deliberately has a distinct API and proof scope from the conditional finite-placement `rocq_goals` export.


Finite quantum replay uses bottom-up exact witnesses for actual gate and measurement pullbacks and matrix sums. Each proposed equality is a separately kernel-checked step over the concrete pad-based interpretation; Python arithmetic only selects witnesses. The boundary still quantifies over the whole classical store, so an incorrect dependency projection or witness cannot establish the theorem. Hermitian projector residuals give reusable positivity certificates, and unsupported residuals stay explicit. Partial gate families must have selector coverage proved from the source classical premises before export; the total interpretation default is never used to fill an unproved source case. Automatic proof attempts run in isolated process groups so a timeout or interruption also stops their Rocq descendants.
