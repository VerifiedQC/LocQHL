"""BBPSSW example inputs and Werner analysis, never imported by the verifier.

The example chooses its four factor names and Bell targets here. Clients may
write different IndexedDefinitions without changing verification or export.
"""

from dataclasses import dataclass
from html import escape
from importlib.resources import files
from itertools import product
import re
import z3
import sympy as sp

from .frontend import SourceError
from .verifier import Obligation, Report
from .derivation import (ImplicationEvidence, MatrixEqualityEvidence, TextEvidence,
                         ProofPlan, ProofGroup, ProofView)
from .indexed_program import IndexedDefinitions, PredicateDefinition
from .indexed import first_acceptance
from .quantum import BELL, I2, X, Z, clean, embed, projector, tensor


def definitions(*, registers=("a_c", "b_c", "a_t", "b_t"),
                counters=("kA", "kB", "kA", "kB"), horizon="n"):
    bell = {(x, z): clean(tensor(I2, X ** x * Z ** z) * BELL)
            for x, z in product((0, 1), repeat=2)}
    passed = clean(sum((projector(tensor(bell[x, z], bell[x, w]))
                       for x, z, w in product((0, 1), repeat=3)), sp.zeros(16)))
    good = clean(sum((projector(tensor(bell[0, z], bell[0, z])) for z in (0, 1)), sp.zeros(16)))
    predicates = {
        "BellPair": PredicateDefinition(("k", "n"),
            'tensor(identity(0,k), local("Bell",k), identity(k+1,n))'),
        "K_pass": PredicateDefinition(("k", "u", "v", "n"),
            'choose("k<n", choose("u=v", I, tensor(identity(0,k+1), E_pass(k+1,n))), Zero)'),
        "K_good": PredicateDefinition(("k", "u", "v", "n"),
            'choose("k<n", choose("u=v", BellPair(k,n), tensor(identity(0,k+1), E_good(k+1,n))), Zero)'),
    }
    return IndexedDefinitions(tuple(registers), dict(zip(registers, counters)),
        {"Pass": passed, "Good": good, "Rej": clean(sp.eye(16)-passed),
         "Bell": embed(projector(BELL), (0, 1), 4)},
        parameters={horizon: 1},
        families=(first_acceptance("E_pass", "Pass", "Rej"),
                  first_acceptance("E_good", "Good", "Rej")), predicates=predicates)



THETA = """kA=kB and (doneA <=> doneB)
and (sentA <=> recvB) and (sentB <=> recvA)
and (recvA => rA=mB) and (recvB => rB=mA)
and (doneA <=> (sentA and recvA)) and (doneA => mA=mB)"""
RANK = "2*(n-kA)-[sentA]-[recvA]"
ACCEPTED = "doneA and doneB and kA=kB and kA<n"


def example(omit_bilateral_gate=None):
    """Load the example's source, optionally removing one party's CNOTs."""
    from .frontend import program
    if omit_bilateral_gate not in (None, "Alice", "Bob"):
        raise ValueError("omit_bilateral_gate must be None, 'Alice' or 'Bob'")
    source = files("verilocq").joinpath("programs/bbpssw.locq").read_text()
    if omit_bilateral_gate:
        a, k = ("a", "A") if omit_bilateral_gate == "Alice" else ("b", "B")
        source = source.replace(f"CNOT[{a}_c[k{k}],{a}_t[k{k}]];", "skip;")
    return program(source)


def verify_specification(protocol, kind="good", *, theta=THETA):
    """Submit this example's explicit specification to the generic verifier."""
    from .frontend import assertion, verify
    if kind not in ("pass", "good"):
        raise ValueError("kind must be 'pass' or 'good'")
    target = "I" if kind == "pass" else "BellPair(kA,n)"
    return verify(f"{{ true ; E_{kind}(0,n) }}", protocol,
                  f"{{ {ACCEPTED} ; {target} }}",
                  invariant=assertion(f"({theta}) and kA<n", f"K_{kind}(kA,mA,mB,n)"),
                  decreases=RANK, definitions=definitions())


def bounds(report, *, fidelity="4/5", attempts=5):
    """Werner bounds for the canonical example specification and factor order.

    Both required triples are rechecked through generic verification on the
    supplied program, using the explicit BBPSSW definitions. A successful
    unrelated triple or user-redefined predicate cannot establish these bounds.
    """
    if not isinstance(fidelity, str) or not re.fullmatch(r"\d+(?:/\d+)?", fidelity):
        raise SourceError("Write fidelity as an exact rational string such as '4/5'")
    try:
        f = sp.Rational(fidelity)
    except (ValueError, ZeroDivisionError):
        raise SourceError("Use an exact fidelity strictly between 1/2 and 1") from None
    if not sp.Rational(1, 2) < f < 1:
        raise SourceError("Use an exact fidelity strictly between 1/2 and 1")
    if type(attempts) is not int or attempts < 1:
        raise SourceError("attempts must be a positive integer proof horizon")
    if not report.verified:
        raise SourceError("Verify the requested triple before computing Werner bounds")
    premises = [verify_specification(report.triple.protocol, kind) for kind in ("pass", "good")]
    if not all(p.verified for p in premises):
        raise SourceError("Werner bounds require both BBPSSW specifications to verify")
    matrices = definitions().matrices
    checks = _werner_checks(matrices["Pass"], matrices["Good"])
    evidence = Report(report.program, "BBPSSW bounds under independent Werner inputs",
                      [o for p in premises for o in p.obligations] + checks)
    evidence.derivation = ProofPlan("Werner bounds", "generic Hoare premises and exact probability analysis", evidence,
        groups=tuple(ProofGroup(f"Hoare premise: {kind}", "generic indexed verification", tuple(p.obligations))
                     for kind, p in zip(("pass", "good"), premises)) +
               (ProofGroup("Probability and fidelity bounds", "exact Werner traces, arithmetic induction, trusted limit rule", tuple(checks)),))
    rho = f*projector(BELL) + (1-f)/3*(sp.eye(4)-projector(BELL))
    p = sp.factor(sp.trace(matrices["Pass"]*tensor(rho, rho)))
    g = sp.factor(sp.trace(matrices["Good"]*tensor(rho, rho)))
    values = {"assumption": "Independent Werner pairs, with the same exact input fidelity F",
              "proof_horizon": attempts, "input_fidelity": f, "p": p, "g": g,
              "accepted_mass_lower_bound": sp.factor(1-(1-p)**attempts),
              "bell_overlap_lower_bound": sp.factor(g/p*(1-(1-p)**attempts)),
              "asymptotic_fidelity": sp.factor(g/p)}
    return ProbabilityBounds(evidence, values)


@dataclass(frozen=True)
class ProbabilityBounds:
    evidence: Report
    values: dict

    @property
    def verified(self):
        return self.evidence.verified

    @property
    def status(self):
        return "VERIFIED" if self.verified else "NOT_VERIFIED"

    def __str__(self):
        v = self.values
        return (f"{self.status}: probability and fidelity bounds\n"
                "Assumption: independent Werner pairs, 1/2 < F < 1, n >= 1.\n"
                "p = F^2 + 2*F*(1-F)/3 + 5*(1-F)^2/9\n"
                "g = F^2 + (1-F)^2/9\n"
                "Pr(accept) >= 1-(1-p)^n\n"
                "Bell overlap of accepted output >= (g/p)*(1-(1-p)^n)\n"
                "lim[n -> infinity] 1-(1-p)^n = 1; g/p > F\n\n"
                f"F = {v['input_fidelity']}, n = {v['proof_horizon']}:\n"
                f"Pr(accept) >= {v['accepted_mass_lower_bound']}\n"
                f"Bell overlap >= {v['bell_overlap_lower_bound']}\n"
                f"g/p = {v['asymptotic_fidelity']}")

    def _repr_html_(self):
        text = f"<pre>{escape(str(self))}</pre>"
        if self.evidence.derivation is not None:
            text += "<details><summary>Expand the bound derivation and its Hoare premises</summary>"
            text += self.evidence.derivation.html(expanded=False) + "</details>"
        return text

    def explain(self, *, matrices=False):
        if self.evidence.derivation is None:
            raise SourceError("No derivation trace was recorded")
        return ProofView(self.evidence.derivation, matrices=matrices)

    __repr__ = __str__


def _smt(name, assumptions, goal):
    solver = z3.Solver()
    solver.set(timeout=10_000)
    solver.add(assumptions, z3.Not(goal))
    answer = solver.check()
    evidence = ImplicationEvidence(assumptions, goal, str(answer))
    if answer == z3.unsat:
        return Obligation(name, "symbolic arithmetic", "PASSED", detail="The negated claim is unsatisfiable", evidence=evidence)
    if answer == z3.unknown:
        return Obligation(name, "symbolic arithmetic", "INCOMPLETE", detail=solver.reason_unknown(), evidence=evidence)
    return Obligation(name, "symbolic arithmetic", "FAILED", detail="A symbolic counterexample exists",
                      witness={str(d): str(solver.model()[d]) for d in solver.model().decls()}, evidence=evidence)


def _matrix_check(name, actual, expected, equation=None):
    difference = clean(actual - expected)
    evidence = MatrixEqualityEvidence(equation or name, actual, expected)
    if difference.is_zero_matrix is True:
        return Obligation(name, "exact matrix identity", "PASSED", detail="Exact symbolic equality", evidence=evidence)
    if difference.is_zero_matrix is False:
        return Obligation(name, "exact matrix identity", "FAILED", detail="The expressions do not satisfy this required identity", evidence=evidence)
    return Obligation(name, "exact matrix identity", "INCOMPLETE", detail="Symbolic equality could not be decided", evidence=evidence)


def _werner_checks(passed, good):
    f = sp.Symbol("F", real=True)
    bell_projector = projector(BELL)
    rho = f * bell_projector + (1 - f) / 3 * (sp.eye(4) - bell_projector)
    p = sp.factor(sp.trace(passed * tensor(rho, rho)))
    g = sp.factor(sp.trace(good * tensor(rho, rho)))
    expected_p = f ** 2 + 2 * f * (1 - f) / 3 + 5 * (1 - f) ** 2 / 9
    expected_g = f ** 2 + (1 - f) ** 2 / 9
    result = [
        _matrix_check("Werner acceptance probability p(F)", sp.Matrix([p]), sp.Matrix([expected_p])),
        _matrix_check("Werner good-output probability g(F)", sp.Matrix([g]), sp.Matrix([expected_g])),
    ]
    zf = z3.Real("F")
    zp = zf * zf + 2 * zf * (1 - zf) / 3 + 5 * (1 - zf) ** 2 / 9
    zg = zf * zf + (1 - zf) ** 2 / 9
    result.append(_smt("Werner range and strict fidelity improvement for 1/2 < F < 1",
                       z3.And(zf > z3.RealVal("1/2"), zf < 1),
                       z3.And(zp > 0, zp < 1, zg > zf * zp, zg <= zp)))
    q, a, b, n = sp.symbols("q p g n", real=True)
    probability = 1 - q ** n
    good_mass = b / a * (1 - q ** n)
    # Substituting q=1-p verifies both induction steps as rational identities.
    step_p = sp.expand(1 - q ** (n + 1) - (a + q * probability)).subs(a, 1 - q)
    step_g = sp.expand(b / a * (1 - q ** (n + 1)) - (b + q * good_mass)).subs(a, 1 - q)
    result.extend([
        _matrix_check("Probability formulas have the zero-horizon base case",
                      sp.Matrix([probability.subs(n, 0), good_mass.subs(n, 0)]), sp.zeros(2, 1)),
        _matrix_check("Geometric acceptance formula satisfies the recurrence", sp.Matrix([sp.simplify(step_p)]), sp.zeros(1)),
        _matrix_check("Geometric good-mass formula satisfies the recurrence", sp.Matrix([sp.simplify(step_g)]), sp.zeros(1)),
    ])
    pp, gg, ss, tt = z3.Reals("bound_p bound_g acceptance_mass good_mass")
    qz = 1 - pp
    result.append(_smt("Probability-bound induction preserves 0 <= good mass <= acceptance mass <= 1",
                       z3.And(pp > 0, pp < 1, gg >= 0, gg <= pp, tt >= 0, tt <= ss, ss <= 1),
                       z3.And(gg + qz*tt >= 0, gg + qz*tt <= pp + qz*ss, pp + qz*ss <= 1)))
    result.append(_smt("The rejection factor satisfies the geometric-limit hypothesis",
                       z3.And(pp > 0, pp < 1), z3.And(1-pp > 0, 1-pp < 1)))
    result.append(Obligation("Apply the geometric-limit rule", "trusted real-analysis rule",
                             "PASSED" if all(o.status == "PASSED" for o in result) else "INCOMPLETE",
                             detail="For 0 < q < 1, q^n tends to zero; applying this standard lemma gives acceptance mass tending to one. No numerical limit is sampled.",
                             evidence=TextEvidence("[Trusted geometric-limit lemma]\n"
                                                   "Premise checked by SMT: 0 < q=1-p < 1.\n"
                                                   "Lemma: lim q^n = 0 for such q.\n"
                                                   "Conclude: lim (1-q^n)=1; the checked g>F*p gives g/p>F.\n"
                                                   "The limit lemma itself is trusted, not proved by Z3.")))
    return result

