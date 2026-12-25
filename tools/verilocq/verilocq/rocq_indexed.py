"""Export input-defined indexed specifications using Core's real array syntax.

The Core has a finite carrier. Generated theorems are conditional on the array
interpretation and mathematical obligations, not an infinite-array soundness
claim. Neither a protocol name nor a Python solver verdict selects a proof.
"""

import ast
import json
from pathlib import Path

import sympy as sp

from .rocq import _Printer, _ident, _list, _fold
from .quantum import GATES
from .syntax import Unsupported


class IndexedPrinter(_Printer):
    def __init__(self, certificate):
        super().__init__(certificate)
        self.local_definitions = self.indexed["local_matrices"]
        self.family_definitions = {f["name"]: f for f in self.indexed["families"]}
        if self.indexed["registers"] != self.registers or self.indexed["counters"] != self.p["array_counters"]:
            raise Unsupported("Indexed export layout differs from the program")
        # Consume the generated distributed skeleton, independently of its
        # Python replay status. Rocq elaborates local rules at these boundaries.
        spec = certificate["specification"]
        tree = spec.get("generated_derivation", {})
        steps = tree.get("steps", [])
        try:
            root = steps[tree["root"]]
            if root["rule"] != "Conseq" or len(root["premises"]) != 1 or root["block"] != {"program": self.p["name"]}:
                raise ValueError
            distributed = steps[root["premises"][0]]
            if distributed["rule"] != "Distributed-tot" or distributed["block"] != {"program": self.p["name"]}:
                raise ValueError
            if root["pre"] != spec["precondition"] or root["post"] != spec["postcondition"]:
                raise ValueError
            premises = [steps[i] for i in distributed["premises"]]
            if len(premises) != 1 + 2 * len(self.p["pairs"]):
                raise ValueError
            if premises[0]["block"]["ast"] != self.p["initialization"]["ast"]:
                raise ValueError
            if premises[0]["post"] != spec["invariant"]:
                raise ValueError
            for i, pair in enumerate(self.p["pairs"]):
                if premises[1+i]["block"]["ast"] != pair["block"]["ast"] or premises[1+i]["post"] != spec["invariant"]:
                    raise ValueError
                if premises[1+len(self.p["pairs"])+i]["block"]["ast"] != pair["block"]["ast"]:
                    raise ValueError
        except (KeyError, IndexError, TypeError, ValueError) as error:
            raise Unsupported("Indexed derivation boundaries do not match the exported program/specification") from error

    def dimension_declarations(self):
        return ["Variable dim : nat.",
                "(* Array placement is an explicit interpretation parameter. *)\nVariable position : qvar -> nat."]

    def register(self, name):
        if name not in self.registers:
            raise Unsupported(f"Unknown array {name}")
        return f"(r_cell q_{_ident(name)} (e_var v_{_ident(self.indexed['counters'][name])}))"

    def matrix(self, record, scalars=None):
        scalars = scalars or self.scalars
        key = json.dumps(record, sort_keys=True)
        if key in self.matrix_names:
            return self.matrix_names[key]
        rows, cols, entries = record["rows"], record["cols"], record["entries"]
        if rows != cols or rows < 1 or len(entries) != rows or any(len(r) != rows for r in entries):
            raise Unsupported("Malformed indexed local matrix")
        name = f"local_matrix_{len(self.matrices)}"
        self.matrix_names[key] = name
        cases = [f"  | {i}%nat, {j}%nat => {scalars.entry(value)}"
                 for i, row in enumerate(entries) for j, value in enumerate(row) if value != "Integer(0)"]
        self.matrices.append(f"Definition {name} : Square {rows} := fun i j =>\n  match i,j with\n" +
                             "\n".join(cases) + "\n  | _, _ => C0\n  end.")
        return name

    def zexpr(self, text, env):
        def read(node):
            if isinstance(node, ast.Name) and node.id in env:
                return env[node.id]
            if isinstance(node, ast.Constant) and type(node.value) is int:
                return f"({node.value})%Z"
            if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
                return f"(- {read(node.operand)})%Z"
            if isinstance(node, ast.BinOp) and type(node.op) in (ast.Add, ast.Sub, ast.Mult):
                op = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(node.op)]
                return f"({read(node.left)} {op} {read(node.right)})%Z"
            raise Unsupported("Unsupported or unbound Rocq index expression")
        return read(ast.parse(text, mode="eval").body)

    def term(self, t, env):
        kind = t["kind"]
        at = lambda key: self.zexpr(t[key], env)
        if kind == "I":
            return "(I (2^dim))"
        if kind == "0":
            return "(@Zero (2^dim) (2^dim))"
        if kind == "local":
            if t["name"] not in self.local_definitions:
                raise Unsupported("Undefined indexed matrix")
            matrix = self.matrix(self.c["matrices"][self.local_definitions[t["name"]]])
            ps = _list([f"position (qv_cell q_{_ident(q)} (Z.to_nat {at('at')}))" for q in self.registers])
            return f"(vl_lift dim {ps} {matrix})"
        if kind == "call":
            if t["family"] not in self.family_definitions:
                raise Unsupported("Undefined indexed family")
            return f"(family_{_ident(t['family'])} {at('lo')} {at('hi')})"
        if kind in ("add", "sub"):
            right = self.term(t["right"], env)
            if kind == "sub":
                right = f"((- C1) .* {right})%M"
            return f"({self.term(t['left'],env)} .+ {right})%M"
        if kind == "tensor":
            # Factors already act on their indicated cells in the global space.
            return _fold("Mmult", [self.term(p, env) for p in t["args"]], "(I (2^dim))")
        if kind == "product":
            binder = "ix_factor"
            body = self.term({"kind": "local", "name": t["name"], "at": "__factor"}, {**env, "__factor": binder})
            return f"(@vl_ix_product dim {at('lo')} {at('hi')} (fun {binder} => {body}))"
        if kind == "sum":
            binder = "ix_" + _ident(t["binder"])
            body = self.term(t["body"], {**env, t["binder"]: binder})
            return f"(@vl_ix_sum dim {at('lo')} {at('hi')} (fun {binder} => {body}))"
        raise Unsupported(f"Unsupported indexed Rocq term: {kind}")

    def quantum(self, record):
        kind = record["kind"]
        if kind in ("identity", "zero"):
            return "q_id" if kind == "identity" else "q_zero"
        if kind == "choice":
            cond = self.formula(record["condition"])
            return f"(q_add (q_cond {cond} {self.quantum(record['yes'])}) (q_cond (f_not {cond}) {self.quantum(record['no'])}))"
        if kind == "sum":
            return f"(q_add {self.quantum(record['left'])} {self.quantum(record['right'])})"
        if kind != "indexed":
            raise Unsupported(f"Unsupported indexed source assertion: {kind}")
        names = [v["name"] for v in self.variables if v["kind"] != "bool"]
        env = {name: "ix_arg_" + _ident(name) for name in names}
        body = self.term(record["term"], env)
        pattern = _list(["v_int " + env[name] for name in names])
        args = _list([f"e_var v_{_ident(name)}" for name in names])
        # Totalization outside well-typed stores is explicit, as for finite q_sym.
        return f"(q_sym (fun vs => Some (match vs with {pattern} => {body} | _ => Zero end)) {args})"

    def operators(self, gate_names):
        shared = (Path(__file__).parent / "proofs" / "indexed_operators.v.inc").read_text()
        cases = []
        for i, name in enumerate(gate_names):
            if name not in GATES:
                raise Unsupported("Indexed Rocq export currently supports exact primitive gates")
            matrix = GATES[name]
            arity = matrix.rows.bit_length()-1
            local = self.matrix(self._sympy_matrix(matrix))
            cases.append(f"  | {i}%nat => if (Nat.eqb (length qs) {arity}%nat && vl_valid_positions dim (map position qs))%bool then vl_lift dim (map position qs) {local} else I (2^dim)")
        gates = "Definition gates (u : usym) (_ : list val) (qs : list qvar) : Square (2^dim) :=\n match u with\n" + "\n".join(cases) + "\n | _ => I (2^dim)\n end."
        p0, p1 = [self.matrix(self._sympy_matrix(sp.diag(1-k,k))) for k in (0,1)]
        measurement = f'''Definition measurements (_ : msym) (qs : list qvar) : measurement dim :=
  mk_measurement dim 2%nat (fun outcome =>
    match qs, outcome with
    | [q], 0%nat => if Nat.ltb (position q) dim then vl_lift dim [position q] {p0} else I (2^dim)
    | [q], 1%nat => if Nat.ltb (position q) dim then vl_lift dim [position q] {p1} else Zero
    | _, 0%nat => I (2^dim)
    | _, _ => Zero
    end).'''
        definitions = []
        for name, family in self.family_definitions.items():
            env = {family["start"]: "lo", family["end"]: "hi"}
            definitions.append(f"Definition family_{_ident(name)} (lo hi : Z) : Square (2^dim) :=\n  {self.term(family['body'],env)}.")
        return [shared, gates, measurement,
                "Definition sigma : interp dim := mk_interp dim functions relations position gates measurements.", *definitions]

    def render(self):
        result = super().render()
        notice = '''(* INDEXED EXPORT: conditional derivation over Core's finite carrier.
   Array accesses remain r_cell with the source index expressions.
   Local matrices, finite sums/products and predicate choices are translated.
   position is a parameter, not a claimed embedding of an infinite register.
   Pending effect/entailment/locality facts are NOT proved by Python verdicts.
   No claim of completed infinite-array soundness is made. *)\n'''
        return notice + result
