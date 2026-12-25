"""Complete Rocq proofs for indexed programs over a block layout.

The proof parameter n of the specification becomes a Rocq variable N, and
Core's finite register holds the attempts 0, ..., N: with B declared arrays,
cell a[i] sits at position B * min(i, N) + a, so attempt i occupies the
positions B*i, ..., B*i + B - 1 in the order of the declared arrays.  Local
matrices act on whole attempts as blocks I ⊗ A ⊗ I, gates and measurements
are QuantumLib's pad_u and pad_ctrl, and every obligation of the generated
derivation is discharged by protocol-independent tactics.  Nothing here
reads a protocol name.  Gates are restricted to X and CNOT, which map
basis vectors to basis vectors, so local identities are checked entry by
entry without expanding matrix products.
"""

from pathlib import Path

from .rocq import _ident, _list
from .rocq_indexed import IndexedPrinter
from .syntax import Unsupported

PROOFS = Path(__file__).parent / "proofs"
MONOMIAL_GATES = {"X": "σx"}


class CompleteIndexedPrinter(IndexedPrinter):
    def __init__(self, certificate):
        super().__init__(certificate)
        self.size = len(self.registers)
        parameters = self.p.get("proof_parameters", {})
        if len(parameters) != 1:
            raise Unsupported("Complete indexed export needs exactly one proof parameter (the number of attempts)")
        (self.horizon, self.lower), = parameters.items()
        if not 1 <= self.size <= 4:
            raise Unsupported("Complete indexed export supports one to four arrays per attempt")
        counters = self.indexed["counters"]
        if set(counters) != set(self.registers):
            raise Unsupported("Every array needs a declared counter")
        for family in self.indexed["families"]:
            self._first_acceptance(family)

    # -- layout ------------------------------------------------------------
    def dimension_declarations(self):
        b = self.size
        return [f"Variable N : nat.",
                f"Hypothesis HN : ({self.lower} <= N)%nat.",
                f"(* Attempt i of every array a is cell a[i]; it sits at {b}*i + a. *)",
                f"Local Notation dim := ({b} * (N + 1))%nat.",
                f"Definition position (q : qvar) : nat :=\n  match q with\n  | qv_cell a i => ({b} * Nat.min i N + a mod {b})%nat\n  | qv_name _ => 0%nat\n  end."]

    def natural_domain(self, variable):
        if variable["name"] == self.horizon:
            return f"(b_eq (e_var v_{_ident(variable['name'])}) (e_int (Z.of_nat N)))"
        return super().natural_domain(variable)

    # -- operators ----------------------------------------------------------
    def term(self, t, env):
        if t["kind"] == "local":
            if t["name"] not in self.local_definitions:
                raise Unsupported("Undefined indexed matrix")
            matrix = self.matrix(self.c["matrices"][self.local_definitions[t["name"]]])
            if self.c["matrices"][self.local_definitions[t["name"]]]["rows"] != 2 ** self.size:
                raise Unsupported("A local matrix must act on one whole attempt")
            return f"(vb_blk N (Z.to_nat {self.zexpr(t['at'], env)}) {matrix})"
        if t["kind"] in ("product", "sum"):
            raise Unsupported("Indexed sums and products are supported inside first-acceptance families only")
        return super().term(t, env)

    def _index_names(self, t, bound=()):
        import ast as _ast
        names = []
        def read(text):
            for node in _ast.walk(_ast.parse(text, mode="eval")):
                if isinstance(node, _ast.Name) and node.id not in bound and node.id not in names:
                    names.append(node.id)
        for key in ("at", "lo", "hi"):
            if key in t:
                read(t[key])
        for key in ("left", "right", "body"):
            if key in t:
                for name in self._index_names(t[key], bound + ((t["binder"],) if key == "body" and "binder" in t else ())):
                    if name not in names:
                        names.append(name)
        for child in t.get("args", []):
            for name in self._index_names(child, bound):
                if name not in names:
                    names.append(name)
        return names

    def quantum(self, record):
        if record["kind"] != "indexed":
            return super().quantum(record)
        used = self._index_names(record["term"])
        names = [v["name"] for v in self.variables if v["kind"] != "bool" and v["name"] in used]
        env = {name: "ix_arg_" + _ident(name) for name in names}
        body = self.term(record["term"], env)
        if not names:
            return f"(q_sym (fun _ => Some {body}) [])"
        pattern = _list(["v_int " + env[name] for name in names])
        args = _list([f"e_var v_{_ident(name)}" for name in names])
        # Only the variables the operator reads are parameters of the symbol.
        return f"(q_sym (fun vs => Some (match vs with {pattern} => {body} | _ => Zero end)) {args})"

    def _first_acceptance(self, family):
        body = family["body"]
        try:
            assert body["kind"] == "sum" and body["lo"] == family["start"] and body["hi"] == family["end"]
            binder = body["binder"]
            product, local, rest = body["body"]["args"]
            assert body["body"]["kind"] == "tensor"
            assert product["kind"] == "product" and product["lo"] == family["start"] and product["hi"] == binder
            assert local["kind"] == "local" and local["at"] == binder
            assert rest["kind"] == "I" and rest["lo"] == f"{binder} + 1" and rest["hi"] == family["end"]
        except (AssertionError, KeyError, TypeError, ValueError) as error:
            raise Unsupported(f"Family {family['name']} is not a first-acceptance sum") from error
        return local["name"], product["name"]

    def operators(self, gate_names):
        cases = []
        for i, name in enumerate(gate_names):
            if name == "CNOT":
                cases.append(f"  | {i}%nat => match qs with\n"
                             f"             | [a; b] => if Nat.eqb (position a) (position b) then I (2^dim)\n"
                             f"                         else pad_ctrl dim (position a) (position b) σx\n"
                             f"             | _ => I (2^dim) end")
            elif name in MONOMIAL_GATES:
                cases.append(f"  | {i}%nat => match qs with [a] => pad_u dim (position a) {MONOMIAL_GATES[name]} | _ => I (2^dim) end")
            else:
                raise Unsupported(f"Complete indexed export supports the gates X and CNOT, not {name}")
        gates = ("Definition gates (u : usym) (_ : list val) (qs : list qvar) : Square (2^dim) :=\n match u with\n"
                 + "\n".join(cases) + "\n | _ => I (2^dim)\n end.")
        measurement = "Definition measurements : msym -> list qvar -> measurement dim := std_mm dim position."
        families = []
        for family in self.indexed["families"]:
            head, reject = self._first_acceptance(family)
            h = self.matrix(self.c["matrices"][self.local_definitions[head]])
            r = self.matrix(self.c["matrices"][self.local_definitions[reject]])
            name = _ident(family["name"])
            families.append(
                f"(* {family['text']} *)\n"
                f"Definition family_{name} (lo hi : Z) : Square (2^dim) :=\n"
                f"  vb_fa N {h} {r} (Z.to_nat (hi - lo)) (Z.to_nat lo).\n"
                f"Lemma family_{name}_sum : forall lo hi, family_{name} lo hi =\n"
                f"  big_sum (fun i => vb_prod N {r} (Z.to_nat lo) i × vb_blk N (Z.to_nat lo + i) {h})%M (Z.to_nat (hi - lo)).\n"
                f"Proof. intros lo hi. apply vb_fa_sum. vb_wf_table. Qed.")
        nf = (PROOFS / "indexed_nf.v.inc").read_text().replace("@B@", str(self.size))
        return [gates, measurement,
                "Definition sigma : interp dim := mk_interp dim functions relations position gates measurements.",
                nf, *families]

    # -- assembly -------------------------------------------------------------
    def _pairs_text(self, case):
        processes = self.p["processes"]
        index = {p["name"]: i for i, p in enumerate(processes)}
        lines = []
        for k, pair in enumerate(self.p["pairs"]):
            a, b = pair["sender"], pair["receiver"]
            i, j, left, right = index[a["process"]], index[b["process"]], a, b
            if i > j:
                i, j, left, right = j, i, b, a
            ai = next(n for n, br in enumerate(processes[i]["branches"]) if br["name"] == left["branch"])
            bi = next(n for n, br in enumerate(processes[j]["branches"]) if br["name"] == right["branch"])
            an = f"{case}_{_ident(left['process']).lower()}_{_ident(left['branch'])}"
            bn = f"{case}_{_ident(right['process']).lower()}_{_ident(right['branch'])}"
            x = f"v_{_ident(b['target'])}"
            e = self.expression(a["value"]["ast"])
            lines += [f"assert (MP{k} : matching_pair {case} {i}%nat {j}%nat {an} {bn} {x} {e}).",
                      f"{{ eapply mk_matching_pair with (a := {ai}%nat) (b := {bi}%nat); cbn; reflexivity || lia. }}",
                      f"pose proof (Hnone _ _ _ _ _ _ MP{k}) as NP{k}. clear MP{k}."]
        return "\n    ".join(lines)

    def _facts(self):
        """Local facts of the declared matrices and families, each checked in Rocq."""
        out = ["Local Open Scope matrix_scope."]
        for m in self.matrix_names.values():
            out += [f"Lemma WF_{m} : WF_Matrix {m}. Proof. vb_wf_table. Qed.\n#[local] Hint Resolve WF_{m} : wf_db.",
                    f"Lemma {m}_adj : {m} † = {m}. Proof. vb_local_eq. Qed.",
                    f"Lemma {m}_idem : {m} × {m} = {m}. Proof. vb_local_eq. Qed.",
                    f"Lemma {m}_blk_effect : forall j, is_effect (dim := dim) (vb_blk N j {m}).\n"
                    f"Proof. intro j. apply vb_blk_effect; [auto with wf_db | exact {m}_adj | exact {m}_idem]. Qed.\n"
                    f"#[local] Hint Resolve {m}_blk_effect : vb_effect."]
        unfold, empty, comm = [], [], ["apply vb_commutes_zero", "apply vb_commutes_id"]
        for family in self.indexed["families"]:
            head, reject = self._first_acceptance(family)
            h = self.matrix_names[self._key(head)]
            r = self.matrix_names[self._key(reject)]
            F = "family_" + _ident(family["name"])
            out += [f"Lemma {F}_HR : {h} × {r} = Zero. Proof. vb_local_eq. Qed.",
                    f"Lemma {F}_RH : {r} × {h} = Zero. Proof. vb_local_eq. Qed.",
                    f"Lemma WF_{F} : forall lo hi, WF_Matrix ({F} lo hi).\nProof. intros lo hi. apply vb_WF_fa; auto with wf_db. Qed.\n#[local] Hint Resolve WF_{F} : wf_db.",
                    f"Lemma {F}_effect : forall lo hi, is_effect (dim := dim) ({F} lo hi).\n"
                    f"Proof. intros lo hi. apply vb_fa_effect; first [solve [auto with wf_db] | exact {h}_adj | exact {r}_adj | exact {h}_idem | exact {r}_idem | exact {F}_HR | exact {F}_RH]. Qed.\n"
                    f"#[local] Hint Resolve {F}_effect : vb_effect.",
                    f"Lemma {F}_comm : forall lo hi j, (0 <= lo)%Z -> (j < Z.to_nat lo)%nat -> vb_commutes N j ({F} lo hi).\n"
                    f"Proof. intros lo hi j H1 H2. unfold {F}. apply vb_fa_comm; [auto with wf_db | auto with wf_db | exact H2]. Qed.",
                    f"Lemma {F}_unfold : forall lo hi, (0 <= lo)%Z -> (lo < hi)%Z -> {F} lo hi = vb_nf (Z.to_nat lo) {h} {r} ({F} (lo + 1)%Z hi).\n"
                    f"Proof.\n  intros lo hi H1 H2. unfold {F}, vb_nf.\n"
                    f"  replace (Z.to_nat (hi - lo)) with (S (Z.to_nat (hi - (lo + 1)))) by lia. rewrite vb_fa_S.\n"
                    f"  replace (S (Z.to_nat lo)) with (Z.to_nat (lo + 1)) by lia. reflexivity.\nQed.",
                    f"Lemma {F}_empty : forall lo hi, (hi <= lo)%Z -> {F} lo hi = Zero.\n"
                    f"Proof. intros lo hi H. unfold {F}. replace (Z.to_nat (hi - lo)) with 0%nat by lia. reflexivity. Qed."]
            unfold.append(f"rewrite {F}_unfold by lia")
            empty.append(f"rewrite {F}_empty by lia")
            comm.append(f"(apply {F}_comm; lia)")
        out += ["Ltac vb_family_unfold := first [" + " | ".join(unfold or ["fail"]) + "].",
                "Ltac vb_family_empty := first [" + " | ".join(empty or ["fail"]) + "].",
                "Ltac vb_comm_tac := first [" + " | ".join(comm) + "].",
                "Local Open Scope R_scope."]
        return out

    def _key(self, name):
        import json as _json
        return _json.dumps(self.c["matrices"][self.local_definitions[name]], sort_keys=True)

    def closing(self, case, theorem, derivation, open_goal):
        self.module, self.theorem = "VeriLocQ_" + _ident(self.p["name"]), theorem
        fields, proofs = [], []
        for field, proposition, _ in derivation.conditions:
            words = proposition.split()
            if proposition.startswith("wf_assertion"):
                proof = "vb_effect_tac."
            elif proposition == "wf_interp Sig":
                proof = "vb_interp_tac."
            elif proposition.startswith("well_formed"):
                proof = "vb_program_tac."
            elif proposition.startswith("entails Sig") and len(words) == 4:
                pre, post = words[2], words[3]
                proof = (f"assert (TP : vl_total Sig {pre}). {derivation.braces(derivation.total(pre))}\n"
                         f"    assert (TQ : vl_total Sig {post}). {derivation.braces(derivation.total(post))}\n"
                         f"    split; [| split].\n"
                         f"    + vb_cls_tac.\n"
                         f"    + intros s H; split; intros _; [exact (TQ s) | exact (TP s)].\n"
                         f"    + vb_qnt_tac.")
            elif "exists z, eval Sig s" in proposition:
                proof = "vb_nonneg_tac."
            elif "no_pair_enabled" in proposition:
                proof = ("intros s H Hnone.\n    " + self._pairs_text(case)
                         + "\n    clear Hnone. vb_deadlock_tac.")
            else:
                raise Unsupported(f"No complete proof procedure for the condition {field}")
            fields.append(f"{field} := _")
            proofs.append(f"  - (* {field} *)\n    {proof}")
        facts = self._facts()
        support = (PROOFS / "indexed_tactics.v.inc").read_text().replace("@CASE@", case).replace("@B@", str(self.size)).replace("@R@", str(2 ** self.size))
        return "\n\n".join([*facts, support,
            f"Lemma {case}_obligations_proved : {case}_obligations.\nProof.\n  refine {{| " + "; ".join(fields) + " |}.\n"
            + "\n".join(proofs) + "\nQed.",
            f"Theorem {theorem}_complete :\n  valid_tot Sig {case}_pre {case} {case}_post.\n"
            f"Proof. exact ({theorem} {case}_obligations_proved). Qed."])

    def render(self):
        text = super().render()
        library = (PROOFS / "indexed_blocks.v.inc").read_text().replace("@B@", str(self.size)).replace("@R@", str(2 ** self.size))
        text = text.replace("From QuantumLib Require Import Matrix Quantum Complex Pad.",
                            "From QuantumLib Require Import Matrix Quantum Complex Pad VectorStates.\n"
                            "From Locqhl.CaseStudies Require Import Common DiagPred.", 1)
        text = text.replace("   STATUS: INCOMPLETE. The final theorem depends on",
                            "   STATUS: COMPLETE when this file compiles: every field of", 1)
        text = text.replace("(* PENDING: ", "(* Obligation: ")
        text = text.replace("(* This record has NOT been proved or instantiated. The lemmas and final\n"
                            "   theorem below explicitly depend on a value of it. *)",
                            "(* The derivation below depends on this record; the lemma\n"
                            "   _obligations_proved after it proves every field. *)")
        marker = "Section Parameters.\n"
        index = text.index(marker)
        text = text[:index] + library + "\n\n" + text[index:]
        return text + f"\nPrint Assumptions {self.module}.{self.theorem}_complete.\n"


def rocq_indexed_complete(certificate):
    return CompleteIndexedPrinter(certificate).render()


FORBIDDEN = ("Admitted", "admit.", "Abort.", "Axiom ", "Parameter ", "(* PENDING")
ALLOWED_AXIOMS = {"ClassicalDedekindReals.sig_not_dec", "ClassicalDedekindReals.sig_forall_dec",
                  "FunctionalExtensionality.functional_extensionality_dep", "Classical_Prop.classic"}


def check_rocq_complete(path, repository, *, cache_dir=None):
    """Compile a complete indexed proof and report the axioms of its final theorem."""
    import re
    from .rocq import check_rocq_goals
    text = Path(path).read_text()
    for word in FORBIDDEN:
        if word in text:
            raise Unsupported(f"A complete proof must not contain {word!r}")
    result = check_rocq_goals(path, repository, cache_dir=cache_dir)
    log = Path(result["log"]).read_text()
    if "Axioms:" not in log and "Closed under the global context" not in log:
        raise Unsupported("Rocq did not report the assumptions of the final theorem")
    axioms = sorted(set(re.findall(r"^([A-Za-z_][\w.]*) :", log.split("Axioms:", 1)[1], re.M))) if "Axioms:" in log else []
    allowed = {a.rsplit(".", 1)[-1] for a in ALLOWED_AXIOMS}
    extra = [a for a in axioms if a.rsplit(".", 1)[-1] not in allowed]
    if extra:
        raise Unsupported(f"The final theorem depends on unexpected axioms: {extra}")
    return {"status": "PROOF_CHECKED", "proof_complete": True, "axioms": axioms,
            "rocq": result["rocq"], "log": result["log"]}


def save_rocq_complete(certificate, path, repository=None, *, cache_dir=None):
    """Write the complete proof; with a repository, only after Rocq has checked it."""
    import tempfile
    text = rocq_indexed_complete(certificate)
    path = Path(path)
    if repository is None:
        path.write_text(text, encoding="utf-8")
        return {"status": "WRITTEN_UNCHECKED", "proof_complete": False, "path": str(path)}
    with tempfile.TemporaryDirectory() as temp:
        trial = Path(temp) / path.name
        trial.write_text(text, encoding="utf-8")
        result = check_rocq_complete(trial, repository, cache_dir=cache_dir)
    path.write_text(text, encoding="utf-8")
    return {**result, "path": str(path)}
