"""Build the concise Hoare-triple walkthrough."""

from pathlib import Path
from textwrap import dedent
import nbformat as nbf

ROOT = Path(__file__).resolve().parents[1]


def md(source):
    return nbf.v4.new_markdown_cell(dedent(source).strip())


def code(source):
    return nbf.v4.new_code_cell(dedent(source).strip())


cells = [
    md(r'''
    # VeriLocQ
    '''),
    code(r'''
    from pathlib import Path
    import re
    import sys

    candidates = [Path.cwd(), Path.cwd() / "tools" / "verilocq", Path.cwd() / "verilocq", Path.cwd().parent]
    ROOT = next(p.resolve() for p in candidates if (p / "verilocq" / "frontend.py").is_file())
    if str(ROOT) not in sys.path:
        sys.path.insert(0, str(ROOT))

    from verilocq import program, assertion, verify

    # Seconds per automatic proof attempt. Increase this for larger examples.
    # A resource limit can leave explicit obligations in the generated file.
    ROCQ_TIMEOUT = 180

    def display_rocq_derivation(source, checked, name):
        record = re.search(rf"Record\s+{re.escape(name)}_obligations\b.*?\n\}}\.", source, re.S)
        remaining = re.search(rf"Context\s*\(remaining\s*:\s*{re.escape(name)}_obligations\s*\)\.", source)
        if checked and checked.get("proof_complete") and not (record or remaining):
            print("PROOF_CHECKED: all conditions are proved; the final theorem has no remaining-obligations argument.\n")
        elif record or remaining:
            print("INCOMPLETE: the generated theorem depends on the following remaining obligations.\n")
        else:
            print("Rocq proof NOT checked as complete.\n")
        if record:
            print(record.group(0) + "\n")
        if remaining:
            print(remaining.group(0) + "\n")
        start = source.index(f"Lemma {name}_derivable")
        end = source.index("End Derivation.", start)
        print(source[start:end])
    '''),
    md(r'''
    ## RSP

    $R(\alpha)=\operatorname{diag}(1,e^{i\alpha})$,
    $|\psi_\alpha\rangle=(|0\rangle+e^{i\alpha}|1\rangle)/\sqrt2$.
    `Equator(alpha)[B]` is its projector.
    '''),
    code(r'''
    rsp = program("""
    program RSP {
      process Alice {
        qubit A;
        phase alpha;
        bit m;
        bool d;

        R(alpha)[A];
        H[A];
        m := M[A];
        d := false;
        do
          [] send: not d; c!m -> d := true;
        od
      }
      ||
      process Bob {
        qubit B;
        bit r, p;

        p := 0;
        do
          [] receive: p = 0; c?r ->
            if r = 1 then Z[B]; fi;
            p := 1;
        od
      }
    }
    """)
    '''),
    code(r'''
    rsp_report = verify(
        "{ 0 <= alpha and alpha < 2*pi ; Bell[A,B] }",
        rsp,
        "{ 0 <= alpha and alpha < 2*pi ; Equator(alpha)[B] }",
        invariant="{ 0 <= alpha and alpha < 2*pi and (d <=> p=1) ; Z[B]^((1-p)*m) * Equator(alpha)[B] }",
        decreases="1-[d]",
    )
    # Use rsp_report.explain() to open all proof steps at once.
    rsp_report
    '''),
    code(r'''
    import json

    # Export the RSP proof data and preview the JSON without dumping every matrix.
    rsp_certificate = rsp_report.certificate()
    certificate_path = ROOT / ".runtime" / "rsp.certificate.json"
    certificate_path.parent.mkdir(parents=True, exist_ok=True)
    rsp_report.save_certificate(certificate_path)

    certificate_preview = {
        "format": rsp_certificate["format"],
        "verdict": rsp_certificate["tool"]["verdict"],
        "rule": rsp_certificate["rule"],
        "specification": {
            key: rsp_certificate["specification"]["source"][key]
            for key in ("pre", "post", "invariant", "decreases")
        },
        "premises": [
            {
                "id": premise["id"],
                "goal": premise["name"],
                "status": premise["status"],
                "evidence": premise["evidence"]["kind"],
            }
            for premise in rsp_certificate["premises"]
        ],
        "matrix_count": len(rsp_certificate["matrices"]),
    }
    print(json.dumps(certificate_preview, indent=2, ensure_ascii=False))
    print(f"Full proof data saved to: {certificate_path}")
    print("This JSON records verification data. The next cell synthesizes and checks Rocq proofs.")
    '''),
    code(r'''
    from shutil import which
    rocq_path = ROOT / ".runtime" / "RSPGoals.v"
    rocq_repository = Path.home() / "LocQHL"
    rocq_check = None
    if which("rocq") and (rocq_repository / "Core" / "Rules.v").is_file():
        rocq_check = rsp_report.save_rocq_auto(rocq_path, rocq_repository, timeout=ROCQ_TIMEOUT)
    else:
        rsp_report.save_rocq_goals(rocq_path)
    rocq_source = rocq_path.read_text()
    print(f"Generated RSP case study: {rocq_path}")
    display_rocq_derivation(rocq_source, rocq_check, "rsp")

    if rocq_check:
        print(json.dumps({k:v for k,v in rocq_check.items() if k != "attempts"}, indent=2))
        for attempt in rocq_check["attempts"]:
            print("PROVED" if attempt["proved"] else "OPEN", attempt["condition"])
    else:
        print("To type-check, install Rocq and pass your LocQHL path to check_rocq_goals().")
    '''),
    md(r'''
    ### Failure: missing Z correction

    For measurement outcome `m=1`, Bob gets $Z|\psi_\alpha\rangle$ instead of $|\psi_\alpha\rangle$.
    '''),
    code(r'''
    bad_rsp = program("""
    program RSPMissingCorrection {
      process Alice {
        qubit A;
        phase alpha;
        bit m;
        bool d;

        R(alpha)[A];
        H[A];
        m := M[A];
        d := false;
        do
          [] send: not d; c!m -> d := true;
        od
      }
      ||
      process Bob {
        qubit B;
        bit r, p;

        p := 0;
        do
          [] receive: p = 0; c?r ->
            # BUG: the conditional Z correction is missing.
            p := 1;
        od
      }
    }
    """)
    '''),
    code(r'''
    bad_rsp_report = verify(
        "{ 0 <= alpha and alpha < 2*pi ; Bell[A,B] }",
        bad_rsp,
        "{ 0 <= alpha and alpha < 2*pi ; Equator(alpha)[B] }",
        invariant="{ 0 <= alpha and alpha < 2*pi and (d <=> p=1) ; Z[B]^((1-p)*m) * Equator(alpha)[B] }",
        decreases="1-[d]",
    )
    bad_rsp_report
    '''),
    md(r'''
    ## Teleportation
    '''),
    code(r'''
    tele = program("""
    program Teleportation {
      state psi;

      process Alice {
        qubits A1, A2;
        bit m1, m2, pA;
        bool dAz, dAx;

        CNOT[A1,A2];
        H[A1];
        m1 := M[A1];
        m2 := M[A2];
        pA := 0;
        dAz := false;
        dAx := false;
        do
          [] send_z: pA = 0 and not dAz; c_z!m1 ->
            dAz := true;
            if dAz and dAx then pA := 1; fi;
          [] send_x: pA = 0 and not dAx; c_x!m2 ->
            dAx := true;
            if dAz and dAx then pA := 1; fi;
        od
      }
      ||
      process Bob {
        qubit B;
        bit i, j, pB;
        bool dBz, dBx;

        pB := 0;
        dBz := false;
        dBx := false;
        do
          [] receive_z: pB = 0 and not dBz; c_z?i ->
            dBz := true;
            if dBz and dBx then
              if j = 1 then X[B]; fi;
              if i = 1 then Z[B]; fi;
              pB := 1;
            fi;
          [] receive_x: pB = 0 and not dBx; c_x?j ->
            dBx := true;
            if dBz and dBx then
              if j = 1 then X[B]; fi;
              if i = 1 then Z[B]; fi;
              pB := 1;
            fi;
        od
      }
    }
    """)
    '''),
    code(r'''
    tele_report = verify(
        "{ true ; rho(psi)[A1] * Bell[A2,B] }",
        tele,
        "{ true ; rho(psi)[B] }",
        invariant="""{
          pA=pB and dAz=dBz and dAx=dBx
          and ((pB=1) <=> (dBz and dBx))
          and (dBz => i=m1) and (dBx => j=m2)
          ; X[B]^((1-pB)*m2) * Z[B]^((1-pB)*m1) * rho(psi)[B]
        }""",
        decreases="2-[dAz]-[dAx]",
    )
    tele_report
    '''),
    md(r'''
    ### Generated Rocq case study

    Open [the generated Teleportation.v](.runtime/Teleportation.v) to read the variable names, program, assertions, local rule applications, `tele_derivable` and final `teleportation` theorem in order.
    The output below previews the last two statements using the LocQHL rules.
    Measurement derivations and intermediate effect and conditional-branch proofs use parameterized lemmas and the core's rules.
    No proof written specifically for this teleportation case is inserted.
    The tool generates finite-case proofs from the input and checks each candidate with Rocq before using it.
    `proof_complete` and the generated source determine whether the theorem is complete or retains explicit obligations.
    `ROCQ_TIMEOUT` in the setup cell controls the seconds allowed per proof attempt; the default budget can leave this larger example partial. Increase it when needed.
    '''),
    code(r'''
    from shutil import which
    tele_rocq_path = ROOT / ".runtime" / "Teleportation.v"
    rocq_repository = Path.home() / "LocQHL"
    tele_rocq_check = None
    if which("rocq") and (rocq_repository / "Core" / "Rules.v").is_file():
        tele_rocq_check = tele_report.save_rocq_auto(tele_rocq_path, rocq_repository, timeout=ROCQ_TIMEOUT)
    else:
        tele_report.save_rocq_goals(tele_rocq_path)
    tele_rocq_source = tele_rocq_path.read_text()
    print(f"Generated teleportation case study: {tele_rocq_path}")
    display_rocq_derivation(tele_rocq_source, tele_rocq_check, "tele")

    if tele_rocq_check:
        print(json.dumps({k:v for k,v in tele_rocq_check.items() if k != "attempts"}, indent=2))
        for attempt in tele_rocq_check["attempts"]:
            print("PROVED" if attempt["proved"] else "OPEN", attempt["condition"])
    else:
        print("To type-check, install Rocq and pass your LocQHL path to check_rocq_goals().")
    '''),
    md(r'''
    ### General Rocq generation: H followed by H

    Two Hadamard gates return $|0\rangle$ to $|0\rangle$.
    This example uses the same general generator and proof procedures as other finite programs.
    The generated [HadamardRoundTrip.v](.runtime/HadamardRoundTrip.v) is compiled by Rocq, and unresolved conditions remain explicit.
    `proof_complete` reports whether every condition was proved, independently of the Python verdict.
    '''),
    code(r'''
    import json
    from shutil import which

    hadamard = program("""
    program HadamardRoundTrip {
      process Alice {
        qubit q;
        H[q];
        H[q];
      }
    }
    """)
    hadamard_report = verify("{ true ; Zero[q] }", hadamard, "{ true ; Zero[q] }")
    hadamard_report.save_certificate(ROOT / ".runtime" / "hadamard.certificate.json")
    print(hadamard_report)

    proof_path = ROOT / ".runtime" / "HadamardRoundTrip.v"
    rocq_repository = Path.home() / "LocQHL"
    if which("rocq") and (rocq_repository / "Core" / "Rules.v").is_file():
        proof_check = hadamard_report.save_rocq_auto(proof_path, rocq_repository, timeout=ROCQ_TIMEOUT)
        print(json.dumps({k: v for k, v in proof_check.items() if k != "attempts"}, indent=2))
        for attempt in proof_check["attempts"]:
            print("PROVED" if attempt["proved"] else "OPEN", attempt["condition"])
        proof_source = proof_path.read_text()
        start = proof_source.index("Lemma hadamardroundtrip_derivable")
        end = proof_source.index("End Derivation.", start)
        print(proof_source[start:end])
        if proof_check["proof_complete"]:
            print("All conditions are proved. The final theorem has no remaining-obligations argument.")
        else:
            print("INCOMPLETE: the theorem still depends on the listed remaining obligations.")
    else:
        print("Rocq proof NOT checked: install Rocq and provide the LocQHL repository to run this cell.")
    '''),
    md(r'''
    ## Entanglement swapping
    '''),
    code(r'''
    swap = program("""
    program EntanglementSwapping {
      process Charlie {
        qubits CA, CB;
        bit m1, m2;
        bool dCA, dCB;

        CNOT[CA,CB];
        H[CA];
        m1 := M[CA];
        m2 := M[CB];
        dCA := false;
        dCB := false;
        do
          [] send_a: not dCA; c_A!m1 -> dCA := true;
          [] send_b: not dCB; c_B!m2 -> dCB := true;
        od
      }
      ||
      process Alice {
        qubit A;
        bit i, pA;

        pA := 0;
        do
          [] receive: pA = 0; c_A?i ->
            if i = 1 then Z[A]; fi;
            pA := 1;
        od
      }
      ||
      process Bob {
        qubit B;
        bit j, pB;

        pB := 0;
        do
          [] receive: pB = 0; c_B?j ->
            if j = 1 then X[B]; fi;
            pB := 1;
        od
      }
    }
    """)
    '''),
    code(r'''
    swap_report = verify(
        "{ true ; Bell[A,CA] * Bell[B,CB] }",
        swap,
        "{ true ; Bell[A,B] }",
        invariant="""{
          (dCA <=> pA=1) and (dCB <=> pB=1)
          and (pA=1 => i=m1) and (pB=1 => j=m2)
          ; X[B]^((1-pB)*m2) * Z[A]^((1-pA)*m1) * Bell[A,B]
        }""",
        decreases="2-[dCA]-[dCB]",
    )
    swap_report
    '''),
    md(r'''
    ## Non-local CNOT
    '''),
    code(r'''
    cnot = program("""
    program NonlocalCNOT {
      state psi[2];

      process Alice {
        qubits C, A;
        bit m1, j, pA;
        bool dA;

        CNOT[C,A];
        m1 := M[A];
        pA := 0;
        dA := false;
        do
          [] send: not dA; c_1!m1 -> dA := true;
          [] receive: pA = 0; c_2?j ->
            if j = 1 then Z[C]; fi;
            pA := 1;
        od
      }
      ||
      process Bob {
        qubits B, T;
        bit m2, i, pB;
        bool dB;

        CNOT[B,T];
        H[B];
        m2 := M[B];
        pB := 0;
        dB := false;
        do
          [] receive: pB = 0; c_1?i ->
            if i = 1 then X[T]; fi;
            pB := 1;
          [] send: not dB; c_2!m2 -> dB := true;
        od
      }
    }
    """)
    '''),
    code(r'''
    cnot_report = verify(
        "{ true ; Bell[A,B] * rho(psi)[C,T] }",
        cnot,
        "{ true ; CNOT[C,T] * rho(psi)[C,T] }",
        invariant="""{
          (dA <=> pB=1) and (dB <=> pA=1)
          ; X[T]^((1-pB)*m1) * Z[C]^((1-pA)*m2) * CNOT[C,T] * rho(psi)[C,T]
        }""",
        decreases="2-[dA]-[dB]",
    )
    cnot_report
    '''),
    md(r'''
    ## Distillation

    A rejection increments `kA,kB` and tests fresh pairs. Agreement sets `doneA,doneB` and exits the loops.
    '''),
    code(r'''
    distill = program("""
    program Distillation {
      process Alice {
        array a_c, a_t;
        nat kA;
        bit mA, rA;
        bool doneA, sentA, recvA;

        kA := 0;
        rA := 0;
        doneA := false;
        CNOT[a_c[kA],a_t[kA]];
        mA := M[a_t[kA]];
        sentA := false;
        recvA := false;
        do
          [] send: not doneA and not sentA; c_A!mA ->
            sentA := true;
            if sentA and recvA then
              if mA = rA then doneA := true;
              else
                kA := kA + 1;
                CNOT[a_c[kA],a_t[kA]];
                mA := M[a_t[kA]];
                sentA := false;
                recvA := false;
              fi;
            fi;
          [] receive: not doneA and not recvA; c_B?rA ->
            recvA := true;
            if sentA and recvA then
              if mA = rA then doneA := true;
              else
                kA := kA + 1;
                CNOT[a_c[kA],a_t[kA]];
                mA := M[a_t[kA]];
                sentA := false;
                recvA := false;
              fi;
            fi;
        od
      }
      ||
      process Bob {
        array b_c, b_t;
        nat kB;
        bit mB, rB;
        bool doneB, sentB, recvB;

        kB := 0;
        rB := 0;
        doneB := false;
        CNOT[b_c[kB],b_t[kB]];
        mB := M[b_t[kB]];
        sentB := false;
        recvB := false;
        do
          [] send: not doneB and not sentB; c_B!mB ->
            sentB := true;
            if sentB and recvB then
              if mB = rB then doneB := true;
              else
                kB := kB + 1;
                CNOT[b_c[kB],b_t[kB]];
                mB := M[b_t[kB]];
                sentB := false;
                recvB := false;
              fi;
            fi;
          [] receive: not doneB and not recvB; c_A?rB ->
            recvB := true;
            if sentB and recvB then
              if mB = rB then doneB := true;
              else
                kB := kB + 1;
                CNOT[b_c[kB],b_t[kB]];
                mB := M[b_t[kB]];
                sentB := false;
                recvB := false;
              fi;
            fi;
        od
      }
    }
    """)
    '''),
    md(r'''
    ### Hoare triples

    $E_n^{pass}$ and $E_n^{good}$ are the paper's first-acceptance effects.
    `K_pass` and `K_good` are its quantum invariants. The proof parameter $n\ge1$ does not bound execution.
    '''),
    code(r'''
    from verilocq.bbpssw import definitions as bbpssw_definitions
    distill_definitions = bbpssw_definitions()
    for name, definition in distill_definitions.predicates.items():
        print(f"{name}{definition.parameters} = {definition.body}")
    '''),
    code(r'''
    theta = """
    kA=kB and (doneA <=> doneB)
    and (sentA <=> recvB) and (sentB <=> recvA)
    and (recvA => rA=mB) and (recvB => rB=mA)
    and (doneA <=> (sentA and recvA)) and (doneA => mA=mB)
    """
    t = "2*(n-kA)-[sentA]-[recvA]"

    distill_pass = verify(
        "{ true ; E_pass(0,n) }",
        distill,
        "{ doneA and doneB and kA=kB and kA<n ; I }",
        invariant=assertion(f"({theta}) and kA<n", "K_pass(kA,mA,mB,n)"),
        decreases=t,
        definitions=distill_definitions,
    )
    distill_pass
    '''),
    code(r'''
    distill_good = verify(
        "{ true ; E_good(0,n) }",
        distill,
        "{ doneA and doneB and kA=kB and kA<n ; BellPair(kA,n) }",
        invariant=assertion(f"({theta}) and kA<n", "K_good(kA,mA,mB,n)"),
        decreases=t,
        definitions=distill_definitions,
    )
    distill_good
    '''),
    md(r'''
    ### Generated indexed Rocq derivation

    The input definitions determine the exported arrays, predicates and derivation.
    The current Core has a finite quantum carrier, so this file leaves array placement and mathematical conditions explicit.
    Successful compilation checks the rules and types, not a completed infinite-array proof.
    '''),
    code(r'''
    distill_good.save_certificate(ROOT / ".runtime" / "distillation.certificate.json")
    distill_good.save_rocq_goals(ROOT / ".runtime" / "Distillation.v")
    print(ROOT / ".runtime" / "Distillation.v")
    from verilocq.rocq import check_rocq_goals
    import shutil
    if shutil.which("rocq") and (Path.home() / "LocQHL" / "Core" / "Rules.v").is_file():
        print(check_rocq_goals(ROOT / ".runtime" / "Distillation.v", Path.home() / "LocQHL"))
    '''),
    md(r'''
    ### Probability and fidelity bounds

    For independent Werner pairs with $1/2<F<1$, the checked first-acceptance triples give the acceptance
    and Bell-overlap bounds below. The bound proof checks the one-attempt probabilities, zero base case,
    geometric recurrences, and strict fidelity improvement.
    '''),
    code(r'''
    from verilocq.bbpssw import bounds as bbpssw_bounds
    distill_bounds = bbpssw_bounds(distill_good, fidelity="4/5", attempts=5)
    distill_bounds
    '''),
    md(r'''
    ## Another indexed loop

    This countdown uses the same verifier and Rocq exporter, with its own roles, arrays and invariant.
    It has no acceptance test, Bell predicate, retry family or proof horizon.
    '''),
    code(r'''
    countdown = program("""
    program Countdown {
      process Producer {
        array data; nat cursor; bit measured;
        cursor := 2;
        do
          [] cursor>0; tick!0 ->
            X[data[cursor]];
            measured := M[data[cursor]];
            cursor := cursor-1;
        od
      } || process Consumer {
        array spare; nat left; bit received;
        left := 2;
        do [] left>0; tick?received -> left := left-1; od
      }
    }
    """)
    '''),
    code(r'''
    from verilocq import IndexedDefinitions
    countdown_definitions = IndexedDefinitions(
        registers=("data", "spare"),
        counters={"data": "cursor", "spare": "left"},
        matrices={"One": [[int(i == j) for j in range(4)] for i in range(4)]},
    )
    countdown_report = verify(
        "{ true ; I }", countdown, "{ cursor=0 and left=0 ; I }",
        invariant="{ cursor=left ; I }", decreases="cursor",
        definitions=countdown_definitions,
    )
    countdown_report
    '''),
    code(r'''
    countdown_report.save_rocq_goals(ROOT / ".runtime" / "Countdown.v")
    print(ROOT / ".runtime" / "Countdown.v")
    if shutil.which("rocq") and (Path.home() / "LocQHL" / "Core" / "Rules.v").is_file():
        print(check_rocq_goals(ROOT / ".runtime" / "Countdown.v", Path.home() / "LocQHL"))
    '''),
    md(r'''
    ## PhaseChoice

    The scheduler chooses 0 or 1. The output predicate records that choice in `s`.
    '''),
    code(r'''
    phase_choice = program("""
    program PhaseChoice {
      gate U {
        0: sqrt(9/10)*I + i*sqrt(1/10)*Z;
        1: sqrt(7/10)*I + i*sqrt(3/10)*Z;
      }

      process Alice {
        qubit A;
        bool a;

        a := false;
        do
          [] choose_zero: not a; c!0 -> a := true;
          [] choose_one:  not a; c!1 -> a := true;
        od
      }
      ||
      process Bob {
        qubit B;
        bit s;
        bool b;

        b := false;
        do
          [] receive: not b; c?s ->
            U(s)[B];
            b := true;
        od
      }
    }
    """)
    '''),
    code(r'''
    phase_report = verify(
        "{ true ; Bell[A,B] }",
        phase_choice,
        "{ true ; U(s)[B] * Bell[A,B] }",
        invariant="{ a <=> b ; U(s)[B]^[a] * Bell[A,B] }",
        decreases="1-[a]",
    )
    phase_report
    '''),
]
cells[1].metadata["jupyter"] = {"source_hidden": True}
cells[5].metadata["tags"] = ["certificate-demo"]
for cell in cells:
    if cell.cell_type == "code" and any(name in cell.source for name in ("save_rocq_goals", "save_rocq_auto")):
        cell.metadata["tags"] = ["rocq-demo"]
notebook = nbf.v4.new_notebook(cells=cells)
notebook.metadata = {
    "kernelspec": {"display_name": "Python (VeriLocQ .venv)", "language": "python", "name": "python3"},
    "language_info": {"name": "python", "file_extension": ".py", "mimetype": "text/x-python"},
}
nbf.write(notebook, ROOT / "Quickstart.ipynb")
print(ROOT / "Quickstart.ipynb")
