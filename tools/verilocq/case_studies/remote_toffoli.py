"""A new source-level case study, using the existing backend unchanged.

Alice owns both controls C,D, Bob owns target Q, and A,B share a Bell pair.
Protocol reference: https://doi.org/10.1007/s11128-021-03191-0 (bipartite case).
Toffoli is expanded into H/CNOT/T gates because there is no native CCNOT.
The existing state parameter syntax stops at two qubits. The finite selectors
below instead range over a tomographically complete set of 64 product states.
No verifier, rule, parser, gate evaluator or exporter is patched by this file.
"""

import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from verilocq import program, verify, assertion, Unsupported



def toffoli_steps(a, b, t):
    """A circuit definition supplied by the case study, not a backend rule."""
    return [f"H[{t}]", f"CNOT[{b},{t}]", f"Phase(1)[{t}]", f"CNOT[{a},{t}]",
            f"Phase(0)[{t}]", f"CNOT[{b},{t}]", f"Phase(1)[{t}]", f"CNOT[{a},{t}]",
            f"Phase(0)[{b}]", f"Phase(0)[{t}]", f"H[{t}]", f"CNOT[{a},{b}]",
            f"Phase(0)[{a}]", f"Phase(1)[{b}]", f"CNOT[{a},{b}]"]


def operator(steps):
    # Program order is left-to-right. Matrix composition is right-to-left.
    return "(" + " * ".join(reversed(steps)) + ")"


SOURCE = Path(__file__).with_suffix(".locq").read_text()
# Reuse the case file's actual gate declarations in the independent local check.
_prefix = SOURCE.split("process Alice", 1)[0]
GATES = _prefix[_prefix.index("{")+1:]


INPUT = "(Prep(c)[C] * Zero[C]) * (Prep(d)[D] * Zero[D]) * (Prep(t)[Q] * Zero[Q])"
TOFFOLI = operator(toffoli_steps("C", "D", "Q"))
COPY_AND = operator(toffoli_steps("C", "D", "B"))
CZ = "(H[D] * CNOT[C,D] * H[D])"
PRE = assertion("true", f"({INPUT}) * Bell[A,B]")
POST = assertion("pA=2 and pB=2", f"{TOFFOLI} * ({INPUT})")
THETA = "pA=pB and (pA>=1 => r=m) and (pA=2 => s=z)"
INVARIANT = assertion(THETA,
    f"X[B]^(m*[pA==0]+z*[pA>=1]) * {COPY_AND}^[pA==0] * "
    f"{CZ}^(z*[pA==1]) * {TOFFOLI}^[pA>=1] * (({INPUT}) * Zero[B])")
RANK = "2-pA"


def backend_hashes():
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted((ROOT/"verilocq").rglob("*")) if p.suffix in (".py", ".inc")}


def verify_case(source=SOURCE, selectors=None):
    def instantiate(q):
        if selectors is not None:
            for name, value in zip(("c", "d", "t"), selectors):
                q = q.replace(f"Prep({name})", f"Prep({value})")
        return q
    pre = PRE if selectors is None else assertion(
        " and ".join(f"{name}={value}" for name, value in zip(("c", "d", "t"), selectors)), instantiate(PRE.quantum))
    inv = INVARIANT if selectors is None else assertion(
        f"({THETA}) and ({pre.classical})", instantiate(INVARIANT.quantum))
    post = assertion(POST.classical, instantiate(POST.quantum))
    return verify(pre, program(source), post, invariant=inv, decreases=RANK)


def check_local_decomposition():
    """Compare with the bit-permutation definition, independent of the circuit."""
    import sympy as sp
    from verilocq.verifier import execute
    from verilocq.quantum import clean
    local = program("program LocalToffoli {" + GATES + "process Owner { qubit C,D,Q; " +
                    "; ".join(toffoli_steps("C", "D", "Q")) + "; } }")._lower()
    paths = execute(local, local.initialization, {})
    ideal = sp.zeros(8)
    for column in range(8):
        a, b, target = (column >> 2) & 1, (column >> 1) & 1, column & 1
        ideal[4*a+2*b+(target ^ (a & b)), column] = 1
    if len(paths) != 1 or clean(paths[0][1] - ideal) != sp.zeros(8):
        raise AssertionError("The supplied local circuit is not exactly Toffoli")
    return "Exact 8x8 equality with |a,b,t> -> |a,b,t xor (a and b)>"


def check_channel():
    """Additional exact case-study audit, separate from the Hoare verifier.

    Use the existing executor on the actual source, including every measurement
    branch. Trace out both ancillas and compare effective Kraus matrices with
    the independent bit-permutation definition. No input states are sampled.
    """
    from itertools import product
    import sympy as sp
    from verilocq.verifier import execute
    from verilocq.quantum import clean, evaluate
    backend = program(SOURCE)._lower()
    initial = {v.name: v.domain[0] for v in backend.variables}
    pending = [(state, matrix, 0) for state, matrix in execute(backend, backend.initialization, initial)]
    finished = []
    while pending:
        state, matrix, depth = pending.pop()
        if evaluate(backend.termination, state, backend):
            finished.append((state, matrix))
            continue
        if depth >= 3:
            raise AssertionError("The expected two-communication protocol did not terminate")
        enabled = [block for _, guard, block in backend.matching_pairs() if evaluate(guard, state, backend)]
        if len(enabled) != 1:
            raise AssertionError("This channel audit requires a unique enabled communication at each step")
        for output, step in execute(backend, enabled[0], state):
            pending.append((output, clean(step*matrix), depth+1))
    def basis_index(data, ancilla):
        bits = dict(zip(("C", "D", "Q"), data)) | dict(zip(("A", "B"), ancilla))
        value = 0
        for q in backend.registers:
            value = 2*value+bits[q]
        return value
    inputs = list(product((0,1), repeat=3))
    embedding = sp.zeros(32,8)
    ideal = sp.zeros(8)
    for column, (a,b,t) in enumerate(inputs):
        ideal[4*a+2*b+(t ^ (a & b)),column] = 1
        for ancilla in ((0,0),(1,1)):
            embedding[basis_index((a,b,t),ancilla),column] = 1/sp.sqrt(2)
    nonzero = 0
    for state, kraus in finished:
        output = clean(kraus*embedding)
        for ancilla in product((0,1),repeat=2):
            effective = output.extract([basis_index(data,ancilla) for data in inputs], list(range(8)))
            if effective == sp.zeros(8):
                continue
            if clean(effective-ideal/2) != sp.zeros(8):
                raise AssertionError(f"Incorrect effective data channel at m={state['m']}, z={state['z']}")
            nonzero += 1
    if nonzero != 4:
        raise AssertionError("Incorrect total channel weight")
    return {"measurement_paths": len(finished), "nonzero_effective_kraus": nonzero,
            "identity": "Every nonzero K_i = U_Toffoli/2, so sum_i K_i rho K_i^dagger = U_Toffoli rho U_Toffoli^dagger",
            "scope": "All three-qubit density operators, including entangled inputs. This audit is not a Rocq proof."}


def check_tomography_basis():
    import sympy as sp
    from verilocq.quantum import projector
    backend = program(SOURCE)._lower()
    family = next(f for f in backend.gate_families if f.name == "Prep")
    if [i for i, _ in family.cases] != list(range(4)):
        raise AssertionError("The input family must contain four tomography states")
    columns = [sp.Matrix(projector(matrix[:,0])).reshape(4,1) for _, matrix in family.cases]
    rank = sp.Matrix.hstack(*columns).rank()
    if rank != 4:
        raise AssertionError("The supplied input projectors do not span the one-qubit operator space")
    return {"one_qubit_operator_rank": rank, "three_qubit_tensor_basis_rank": rank**3,
            "states": ["0", "1", "+", "+i"]}


def additional_checks():
    """Adversarial inputs and supported-syntax limits, without monkeypatching."""
    result = {"channel": check_channel(), "tomography_basis": check_tomography_basis(), "broken": {}, "limits": {}}
    mutations = {
        "missing_Bob_X": ("if r=1 then X[B]; fi;", "skip;"),
        "missing_Alice_CZ": ("if s=1 then H[D]; CNOT[C,D]; H[D]; fi;", "skip;"),
        "missing_Bob_CNOT": ("CNOT[B,Q];", "skip;"),
    }
    for name, (before, after) in mutations.items():
        assert before in SOURCE
        report = verify_case(SOURCE.replace(before, after), selectors=(2,2,0))
        if report.verified:
            raise AssertionError(f"Faulty protocol passed: {name}")
        result["broken"][name] = [o.as_dict() for o in report.obligations if o.status != "PASSED"]
    probes = {
        "native_Toffoli": "program Native { process P { qubit C,D,Q; Toffoli[C,D,Q]; } }",
        "arbitrary_three_qubit_state": "program State { state psi[3]; process P { qubit C,D,Q; skip; } }",
        "seven_qubit_tripartite_layout": "program Layout { process A { qubit C,E; } || process B { qubit D,F; } || process Charlie { qubit G,H,Q; } }",
    }
    for name, source in probes.items():
        try:
            program(source)._lower()
        except Unsupported as error:
            result["limits"][name] = str(error)
        else:
            raise AssertionError(f"Expected existing syntax limit changed: {name}")
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--single", action="store_true", help="Only certify the coherent input |++0>")
    parser.add_argument("--export", action="store_true", help="Save the generated certificate and Rocq goals")
    parser.add_argument("--checks", action="store_true", help="Run channel, mutation and syntax-limit audits")
    parser.add_argument("--split", action="store_true", help="Call the unchanged verifier separately for all 64 tomography inputs")
    args = parser.parse_args()
    before = backend_hashes()
    out = ROOT/".runtime"/"remote_toffoli"
    out.mkdir(parents=True, exist_ok=True)
    (out/"RemoteToffoli.locq").write_text(SOURCE)
    print(check_local_decomposition(), flush=True)
    if args.checks:
        checks = additional_checks()
        checks["backend_unchanged"] = before == backend_hashes()
        (out/"checks.json").write_text(json.dumps(checks,indent=2))
        print(json.dumps(checks,indent=2),flush=True)
    if args.split:
        from itertools import product
        basis = check_tomography_basis()
        records = []
        started = time.monotonic()
        for selectors in product(range(4), repeat=3):
            report = verify_case(selectors=selectors)
            records.append({"selectors": list(selectors), "status": report.status, "obligations": report.records()})
            print(f"{len(records)}/64 {selectors}: {report.status}", flush=True)
        result = {"status": "VERIFIED" if all(r["status"] == "VERIFIED" for r in records) else "NOT_VERIFIED",
                  "cases": records, "elapsed_seconds": time.monotonic()-started,
                  "backend_unchanged": before == backend_hashes(),
                  "tomography_basis": basis,
                  "scope": "64 independent calls to the same public verify API, covering the product Pauli eigenprojector basis"}
        (out/"tomography.result.json").write_text(json.dumps(result,indent=2))
        print(json.dumps({k:v for k,v in result.items() if k != "cases"},indent=2),flush=True)
        if result["status"] != "VERIFIED" or not result["backend_unchanged"]:
            raise SystemExit(1)
        return
    start = time.monotonic()
    report = verify_case(selectors=(2,2,0) if args.single else None)
    print(report.details(), flush=True)
    print("Elapsed seconds:", round(time.monotonic()-start, 2), flush=True)
    result = {"status": report.status, "selectors": [2,2,0] if args.single else "all 4^3=64 tomography inputs",
              "pre": str(report.triple.pre), "invariant": report.specification["source"]["invariant"],
              "post": str(report.triple.post), "rank": RANK,
              "obligations": report.records(), "backend_unchanged": before == backend_hashes()}
    (out/("single.result.json" if args.single else "result.json")).write_text(json.dumps(result, indent=2))
    if args.export:
        stem = "RemoteToffoliSingle" if args.single else "RemoteToffoli"
        report.save_certificate(out/(stem+".certificate.json"))
        report.save_rocq_goals(out/(stem+".v"))
        print("Generated:", out/(stem+".v"), flush=True)
    if before != backend_hashes():
        raise AssertionError("Backend files changed")
    if not report.verified:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
