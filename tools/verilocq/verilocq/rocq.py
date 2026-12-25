"""Export finite certificates as open goals against VerifiedQC/LocQHL.

This is a goal printer, not a proof-certificate checker.  Concrete operators
are translated, while Python verdicts and solver answers are never trusted as
Rocq proofs. Case-study derivations apply the real rules, conditional on an
explicit record of remaining proof obligations. No instance of that record is
invented. Serialized scalars are read with a restricted
AST visitor, never eval(), sympify(), or parse_expr().
"""

import argparse
import ast
import hashlib
import json
from functools import reduce
from pathlib import Path
import re
import shutil
import subprocess

import sympy as sp
import z3

from .certificate import FORMAT
from .quantum import GATES, embed, phase_symbol
from .syntax import Unsupported


_FUNCTIONS = {name: i for i, name in enumerate(
    ("add", "sub", "mul", "neg", "ite", "and", "or", "not", "eq", "lt", "gt", "iff", "xor"))}


def _ident(name):
    if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name):
        raise Unsupported(f"Invalid Rocq export identifier: {name!r}")
    return name


def _list(items):
    return "[" + "; ".join(items) + "]"


def _fold(operator, parts, empty):
    result = empty if not parts else parts[-1]
    for part in reversed(parts[:-1]):
        result = f"({operator} {part} {result})"
    return result


class _Scalar:
    """Translate the small exact scalar vocabulary used by finite matrices."""

    def __init__(self, symbols):
        self.symbols = symbols

    @staticmethod
    def _call(node, name):
        return isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == name

    @staticmethod
    def _integer(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return node.value
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -_Scalar._integer(node.operand)
        if _Scalar._call(node, "Integer") and len(node.args) == 1:
            return _Scalar._integer(node.args[0])
        raise Unsupported("Expected an exact integer in a serialized matrix")

    def real(self, node):
        if self._call(node, "Integer"):
            return f"({self._integer(node)})%R"
        if self._call(node, "Rational") and len(node.args) == 2:
            a, b = map(self._integer, node.args)
            if b == 0:
                raise Unsupported("Zero denominator in a serialized matrix")
            return f"({a} / {b})%R"
        if isinstance(node, ast.Name) and node.id == "pi":
            return "PI"
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id == "Symbol" and len(node.args) == 1 and isinstance(node.args[0], ast.Constant):
                kind, expression = self.symbols.get(node.args[0].value, (None, None))
                if kind == "real":
                    return expression
            if node.func.id in ("sin", "cos") and len(node.args) == 1:
                return f"({node.func.id} {self.real(node.args[0])})"
            if node.func.id in ("Add", "Mul") and node.args:
                op = "+" if node.func.id == "Add" else "*"
                return "(" + f" {op} ".join(self.real(a) for a in node.args) + ")%R"
            if node.func.id == "Pow" and len(node.args) == 2:
                exponent = node.args[1]
                if self._call(exponent, "Rational") and list(map(self._integer, exponent.args)) == [1, 2]:
                    base = node.args[0]
                    if not ((self._call(base, "Integer") and self._integer(base) >= 0) or
                            (self._call(base, "Rational") and len(base.args) == 2 and
                             self._integer(base.args[0]) >= 0 and self._integer(base.args[1]) > 0)):
                        raise Unsupported("Rocq export only supports square roots of nonnegative rational constants")
                    return f"(sqrt {self.real(node.args[0])})"
                n = self._integer(exponent)
                power = f"({self.real(node.args[0])} ^ {abs(n)})%R"
                return power if n >= 0 else f"(/ {power})%R"
        raise Unsupported(f"Unsupported real scalar for Rocq: {ast.dump(node)}")

    def complex(self, node):
        if isinstance(node, ast.Name) and node.id == "I":
            return "((0, 1)%R : C)"
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            name = node.func.id
            if name in ("Symbol", "UnitPhase", "StateAmplitude") and len(node.args) == 1 and isinstance(node.args[0], ast.Constant):
                kind, expression = self.symbols.get(node.args[0].value, (None, None))
                if kind:
                    return f"(RtoC {expression})" if kind == "real" else expression
                raise Unsupported(f"Undeclared matrix symbol: {node.args[0].value}")
            if name in ("Add", "Mul") and node.args:
                return _fold("Cplus" if name == "Add" else "Cmult", [self.complex(a) for a in node.args], "C0")
            if name == "conjugate" and len(node.args) == 1:
                return f"(Cconj {self.complex(node.args[0])})"
            if name == "Pow" and len(node.args) == 2:
                try:
                    n = self._integer(node.args[1])
                except Unsupported:
                    return f"(RtoC {self.real(node)})"
                power = f"(Cpow {self.complex(node.args[0])} {abs(n)})"
                return power if n >= 0 else f"(Cinv {power})"
        return f"(RtoC {self.real(node)})"

    def entry(self, source):
        try:
            tree = ast.parse(source, mode="eval")
        except (SyntaxError, TypeError) as error:
            raise Unsupported("Invalid serialized matrix entry") from error
        return self.complex(tree.body)


_SUPPORT = r'''
(* The fixed classical structure used by the exported program. *)
Definition value_eq (x y : val) : bool :=
  match x, y with
  | v_bool a, v_bool b => Bool.eqb a b
  | v_int a, v_int b => Z.eqb a b
  | v_real a, v_real b => if Req_EM_T a b then true else false
  | _, _ => false
  end.

Definition value_lt (x y : val) : bool :=
  match x, y with
  | v_int a, v_int b => Z.ltb a b
  | v_real a, v_real b => if Rlt_dec a b then true else false
  | _, _ => false
  end.

Definition relations (r : relsym) (vs : list val) : bool :=
  match r, vs with
  | 0%nat, [a; b] => value_eq a b
  | 1%nat, [a; b] => value_lt a b
  | 2%nat, [a; b] => value_lt b a
  | 3%nat, [v_int a; v_int lower] => Z.leb lower a
  | _, _ => false
  end.

Definition functions (f : funsym) (vs : list val) : val :=
  match f, vs with
  | 0%nat, [v_int a; v_int b] => v_int (a+b)
  | 1%nat, [v_int a; v_int b] => v_int (a-b)
  | 2%nat, [v_int a; v_int b] => v_int (a*b)
  | 3%nat, [v_int a] => v_int (-a)
  | 4%nat, [v_bool c; a; b] => if c then a else b
  | 5%nat, [v_bool a; v_bool b] => v_bool (andb a b)
  | 6%nat, [v_bool a; v_bool b] => v_bool (orb a b)
  | 7%nat, [v_bool a] => v_bool (negb a)
  | 8%nat, [a; b] => v_bool (value_eq a b)
  | 9%nat, [a; b] => v_bool (value_lt a b)
  | 10%nat, [a; b] => v_bool (value_lt b a)
  | 11%nat, [v_bool a; v_bool b] => v_bool (Bool.eqb a b)
  | 12%nat, [v_bool a; v_bool b] => v_bool (xorb a b)
  | _, _ => v_int 0
  end.

Lemma entails_self {n} (S : interp n) (G : assertion n) : entails S G G.
Proof.
  split; [auto | split; [tauto |]].
  intros s X Y H HX HY. rewrite HX in HY. inversion HY; subst.
  unfold lowner. replace (Y .+ (- C1) .* Y)%M with (@Zero (2^n) (2^n)).
  - apply psd_zero.
  - lma.
Qed.

(* Binary measurement WP. The finite distributed derivation below proves it
   using Meas, Aux_Subst and Branch_Accum, rather than trusting a WP rule. *)
Definition binary_measure_pre_unguarded {n} (Q : assertion n) (x : var)
    (M : msym) (qs : list reg) : assertion n :=
  mk_assertion
    (f_and (formula_subst (classical_part Q) x (e_int 0%Z))
           (formula_subst (classical_part Q) x (e_int 1%Z)))
    (q_add (q_meas M (e_int 0%Z) qs (qpred_subst (quantum_part Q) x (e_int 0%Z)))
           (q_meas M (e_int 1%Z) qs (qpred_subst (quantum_part Q) x (e_int 1%Z)))).

(* Absorb the classical assertion into its effect before accumulating
   measurement outcomes. This preserves its quantitative meaning, including
   postconditions true on only some outcomes. *)
Definition quantitative_assertion {n} (Q : assertion n) : assertion n :=
  mk_assertion f_true (q_cond (classical_part Q) (quantum_part Q)).

Definition binary_measure_pre {n} (Q : assertion n) x M qs : assertion n :=
  binary_measure_pre_unguarded (quantitative_assertion Q) x M qs.

Definition conditional_pre {n} (b : bexpr) (T F : assertion n) : assertion n :=
  mk_assertion
    (f_and (f_imp (f_bexp b) (classical_part T))
           (f_imp (f_not (f_bexp b)) (classical_part F)))
    (q_add (q_cond (f_bexp b) (quantum_part T))
           (q_cond (f_not (f_bexp b)) (quantum_part F))).
'''


def _tree(commands):
    """Keep the same association as Syntax.seq_all and the printed blocks."""
    if not commands:
        return {"kind": "skip"}
    first, *rest = commands
    return first if not rest else {"kind": "seq", "left": first, "right": _tree(rest)}


class _Derivation:
    """Construct Seq/Assign/Unitary/Init/Skip/If derivations, leaving honest leaves."""

    def __init__(self, printer, mode):
        self.p, self.mode = printer, mode
        self.cuts, self.conditions, self.index = [], [], 0
        self.condition_ids = {}
        self.transforms = {}
        self.commands = {}
        self.automatic = True

    def require(self, name, proposition, explanation):
        if proposition in self.condition_ids:
            return self.condition_ids[proposition]
        field = "pending_" + name
        self.conditions.append((field, proposition, explanation))
        self.condition_ids[proposition] = field
        return field

    def use(self, field):
        if field.startswith("proof:"):
            return field[len("proof:"):]
        return f"exact ({field} remaining)."

    def wf(self, assertion, name):
        if self.automatic:
            if assertion.endswith("_rank_post"):
                return "proof:apply vl_wf_identity."
            transform = self.transforms.get(assertion)
            if transform:
                kind, *args = transform
                if kind == "quant":
                    return "proof:apply vl_wf_quantitative. " + self.use(self.wf(args[0], name))
                if kind == "assign":
                    return "proof:apply vl_wf_subst. " + self.use(self.wf(args[0], name))
                if kind == "if":
                    return "proof:apply vl_wf_cond.\n" + "\n".join(self.braces(self.use(self.wf(q, name))) for q in args)
                if kind in ("gate", "measure"):
                    interp = self.require("interpretation", "wf_interp Sig", "Prove concrete gates, measurements and locality are well formed.")
                    rule = "vl_wf_gate" if kind == "gate" else "vl_wf_binary"
                    proofs = [self.use(interp)]
                    if kind == "measure":
                        proofs.append("intro; reflexivity.")
                    proofs.append(self.use(self.wf(args[0], name)))
                    return "proof:apply " + rule + ".\n" + "\n".join(self.braces(p) for p in proofs)
        return self.require(name + "_effect", f"wf_assertion Sig {assertion}", "Prove this assertion denotes an effect.")

    def total(self, assertion):
        transform = self.transforms.get(assertion)
        if not transform:
            return "vl_total_base."
        kind, *args = transform
        if kind == "if":
            return "apply vl_total_cond."
        if kind == "quant":
            return "unfold vl_total, quantitative_assertion; intro; apply vl_cond_defined."
        rule = {"assign": "vl_total_subst", "gate": "vl_total_gate", "reset": "vl_total_init", "measure": "vl_total_binary"}[kind]
        extra = "\n{ intro; reflexivity. }" if kind == "measure" else ""
        return f"apply {rule}.{extra}\n" + self.braces(self.total(args[0]))

    @staticmethod
    def braces(proof):
        return "{ " + proof.replace("\n", "\n  ") + " }"

    def wp(self, command, post, prefix):
        if command["kind"] == "seq":
            middle, second = self.wp(command["right"], post, prefix)
            pre, first = self.wp(command["left"], middle, prefix)
            return pre, f"eapply Seq with (Δ := {middle}).\n{self.braces(first)}\n{self.braces(second)}"
        tag = prefix + "_" + str(self.index)
        self.index += 1
        kind = command["kind"]
        pre = tag + "_pre"
        self.commands[pre] = command
        block = self.p.tree_block(command)
        if kind == "if":
            yes, yes_proof = self.wp(_tree(command["then"]), post, prefix + "_then")
            no, no_proof = self.wp(_tree(command["else"]), post, prefix + "_else")
            guard = self.p.boolean(command["condition"]["ast"])
            self.cuts.append(f"Definition {pre} : assertion dim := conditional_pre {guard} {yes} {no}.")
            self.transforms[pre] = ("if", yes, no)
            branches = []
            for label, target, restriction, proof in (("then", yes, guard, yes_proof), ("else", no, f"(b_not {guard})", no_proof)):
                if self.automatic:
                    bridge = "proof:apply vl_cond_" + label + ".\n" + self.total(target)
                else:
                    bridge = self.require(tag + "_" + label, f"entails Sig (assertion_restrict {pre} {restriction}) {target}", "Classical implication and equality/order of the guarded quantum effects.")
                branches.append(f"eapply Conseq with (Γ := {target}) (Δ := {post}).\n" +
                                self.braces(self.use(self.wf(post, tag))) + "\n" + self.braces(self.use(bridge)) + "\n" +
                                self.braces(proof) + "\n{ apply entails_self. }")
            return pre, "apply If.\n" + "\n".join(self.braces(b) for b in branches)
        if kind == "skip":
            return post, "apply Skip. " + self.use(self.wf(post, tag))
        if kind == "assign":
            expression = self.p.expression(command["value"]["ast"])
            transformer = f"assertion_subst {post} v_{_ident(command['target'])} {expression}"
            rule = "Assign"
        elif kind == "gate":
            args = _list([self.p.parameter(p) for p in command["parameters"]])
            registers = _list([self.p.register(q) for q in command["targets"]])
            transformer = f"pre_unitary {post} u_{_ident(command['name'])} {args} {registers}"
            rule = "Unitary"
        elif kind == "reset":
            transformer = f"pre_init {post} {self.p.register(command['qubit'])}"
            rule = "Init"
        elif kind == "measure":
            transformer = f"binary_measure_pre {post} v_{_ident(command['target'])} 0%nat [{self.p.register(command['qubit'])}]"
            self.cuts.append(f"Definition {pre} : assertion dim := {transformer}.")
            self.transforms[pre] = (kind, post)
            if self.automatic:
                x = "v_" + _ident(command["target"])
                qs = "[" + self.p.register(command["qubit"]) + "]"
                fresh = str(len(self.p.variables) + 1) + "%nat"
                branches = []
                measured_post = f"(quantitative_assertion {post})"
                for k in (0, 1):
                    measured = self.braces("apply Meas.\n" + self.braces("apply vl_wf_quantitative. " + self.use(self.wf(post, tag))) +
                                           "\n{ vm_compute; intuition congruence. }\n{ discriminate. }")
                    branches.append(f'''change (seq_derives Sig
  (assertion_subst (pre_meas {measured_post} {x} {fresh} 0%nat {qs}) {fresh} (e_int {k}))
  ({block})
  (assertion_subst (post_meas {measured_post} {x} {fresh}) {fresh} (e_int {k}))).
apply Aux_Subst.
{self.braces("vm_compute; intuition congruence.")}
{measured}''')
                proofs = [self.use(self.wf(post, tag)), self.use(self.wf(pre, tag)),
                          "apply vl_outcomes_separate; intros; reflexivity.", *branches]
                return pre, "apply vl_binary_measure.\n" + "\n".join(self.braces(p) for p in proofs)
            leaf = self.require(tag + "_measurement", f"seq_derives Sig {pre} ({block}) {post}",
                                "OPEN measurement derivation: Meas + Aux_Subst + Branch_Accum. Not generated yet.")
            return pre, self.use(leaf)
        else:
            raise Unsupported(f"No Rocq derivation structure for {kind}")
        self.cuts.append(f"Definition {pre} : assertion dim := {transformer}.")
        self.transforms[pre] = (kind, post)
        return pre, f"apply {rule}. " + self.use(self.wf(post, tag))

    def local(self, name, command, pre, post, block, *, quantitative=True):
        # Classical assertions carry quantitative mass. Absorb the whole target
        # before WP, rather than demanding its classical formula on zero-mass
        # quantum branches. Ranking triples deliberately retain the stronger
        # demonic classical condition needed for every measurement outcome.
        normalized = quantitative
        target = name + "_target" if normalized else post
        if normalized:
            self.cuts.append(f"Definition {target} : assertion dim := quantitative_assertion {post}.")
            self.transforms[target] = ("quant", post)
        wp, proof = self.wp(command, target, name)
        bridge = self.require(name + "_boundary", f"entails Sig {pre} {wp}",
                              "Prove the requested precondition entails the calculated quantitative WP.")
        formed = self.wf(target, name)
        body = f"""eapply Conseq with (Γ := {wp}) (Δ := {target}).
  - {self.use(formed)}
  - {self.use(bridge)}
  - {proof.replace(chr(10), chr(10) + '    ')}
  - apply entails_self."""
        if normalized:
            body = body.replace("\n  - ", "\n  + ")
            body = f"""apply (Assert_Eq Sig {pre} {pre} {target} {post} ({block})).
  - {body.replace(chr(10), chr(10) + '    ')}
  - intros s rho _; reflexivity.
  - apply vl_quantitative_equiv."""
        return f"""Lemma {name} :
  Sig ⊢ {{{{ {pre} }}}} ({block}) {{{{ {post} }}}}.
Proof.
  {body}
Qed.
"""


def _check_gate_family_coverage(certificate):
    """Reject partial gate interpretations on reachable classical premises.

    This is a source well-definedness check, independent of every recorded
    solver verdict. A failed or undecidable coverage query never exports the
    totalized Rocq default as if it were the source's missing gate case.
    """
    program=certificate['program']
    families={f['name']:{c['selector'] for c in f['cases']} for f in program['gate_families']}
    if not families:return
    variables=program['variables']+[v for p in program['processes'] for v in p['variables']]
    if any(v['domain'] is None for v in variables):return
    symbols={v['name']:(z3.Bool(v['name']) if type(v['domain'][0]) is bool else z3.Int(v['name'])) for v in variables}
    def read(node):
        kind=node['kind'];args=node.get('args',[])
        if kind in ('int','bool'):return z3.BoolVal(node['value']) if kind=='bool' else z3.IntVal(node['value'])
        if kind=='var':return symbols[node['name']]
        a=[read(x) for x in args]
        operations={'add':lambda:sum(a,z3.IntVal(0)), 'sub':lambda:a[0]-a[1],
          'mul':lambda:reduce(lambda x,y:x*y,a,z3.IntVal(1)),
          'neg':lambda:-a[0], 'ite':lambda:z3.If(*a), 'and':lambda:z3.And(*a),
          'or':lambda:z3.Or(*a), 'not':lambda:z3.Not(a[0]), 'eq':lambda:a[0]==a[1],
          'iff':lambda:a[0]==a[1], 'implies':lambda:z3.Implies(*a), 'xor':lambda:z3.Xor(*a), 'lt':lambda:a[0]<a[1],
          'gt':lambda:a[0]>a[1], 'le':lambda:a[0]<=a[1], 'ge':lambda:a[0]>=a[1]}
        if kind not in operations:raise Unsupported('Unsupported gate-selector coverage expression')
        return operations[kind]()
    domains=z3.And(*(z3.Or(*(symbols[v['name']]==value for value in v['domain'])) for v in variables))
    def wp(block,post):
        for command in reversed(block):
            kind=command['kind']
            if kind=='assign':post=z3.substitute(post,(symbols[command['target']],read(command['value']['ast'])))
            elif kind=='measure':post=z3.And(*(z3.substitute(post,(symbols[command['target']],z3.IntVal(i))) for i in (0,1)))
            elif kind=='if':
                condition=read(command['condition']['ast'])
                post=z3.And(z3.Implies(condition,wp(command['then'],post)),z3.Implies(z3.Not(condition),wp(command['else'],post)))
            elif kind=='gate' and command['name'] in families:
                selector=read(command['parameters'][0]['ast'])
                post=z3.And(z3.Or(*(selector==case for case in families[command['name']])),post)
        return post
    def check(condition,block):
        solver=z3.Solver();solver.set(timeout=10000)
        solver.add(domains,condition,z3.Not(wp(block,z3.BoolVal(True))))
        if solver.check()!=z3.unsat:
            raise Unsupported('A gate-family selector is not proved to have a defined source case')
    spec=certificate['specification']
    initial=[c for p in program['processes'] for c in p['initialization']['ast']]
    check(read(spec['precondition']['classical']['ast']),initial)
    if spec.get('invariant'):
        for pair in program['pairs']:
            guard=z3.And(read(spec['invariant']['classical']['ast']),
                         *(read(actor['guard']['ast']) for actor in (pair['sender'],pair['receiver'])))
            check(guard,pair['block']['ast'])


class _Printer:
    def __init__(self, certificate):
        if certificate.get("format") != FORMAT:
            raise Unsupported(f"Rocq export requires {FORMAT}")
        self.c = certificate
        self.p = certificate.get("program")
        spec = certificate.get("specification", {})
        self.indexed = spec.get("indexed")
        if self.p and spec.get("precondition"):
            _check_gate_family_coverage(certificate)
        if not self.p or not spec.get("precondition") or (spec.get("hoare_triples") and not self.indexed):
            raise Unsupported("Rocq goal export supports finite-register certificates; indexed distillation needs an array model")
        if certificate.get("rule") not in ("Distributed-tot", "Distributed", "Local WP / Conseq"):
            raise Unsupported("Unsupported top-level Rocq export rule")
        self.registers = self.p["registers"]
        self.n = len(self.registers)
        if not 1 <= self.n <= 6:
            raise Unsupported("Rocq goal export supports one to six finite qubits")
        self.variables = self.p["variables"] + [v for p in self.p["processes"] for v in p["variables"]]
        self.varnames = {v["name"] for v in self.variables}
        if not self.indexed and any(v["domain"] is None for v in self.variables):
            raise Unsupported("Rocq export requires finite classical domains")
        self.phases = [s["parameter"] for s in certificate["symbols"] if s["kind"] == "phase"]
        self.symbols = {}
        self.context = []
        for phase in self.phases:
            name = "angle_" + _ident(phase)
            self.context += [f"Variable {name} : R.", f"Hypothesis domain_{phase} : (0 <= {name} < 2*PI)%R."]
            self.symbols["phase_" + phase] = ("complex", f"(Cexp {name})")
        for state in self.p["state_parameters"]:
            name = _ident(state["name"])
            if state["qubits"] == 1:
                self.context += [f"Variables theta_{name} phi_{name} : R."]
                self.symbols[f"state_{name}_theta"] = ("real", f"theta_{name}")
                self.symbols[f"state_{name}_phase"] = ("complex", f"(Cexp phi_{name})")
            elif state["qubits"] == 2:
                amplitudes = [f"amp_{name}_{i}" for i in range(4)]
                self.context += [f"Variables {' '.join(amplitudes)} : C."]
                norm = _fold("Cplus", [f"(Cmult {a} (Cconj {a}))" for a in amplitudes], "C0")
                self.context += [f"Hypothesis normalized_{name} : {norm} = C1."]
                self.symbols.update({f"amplitude_{name}_{i}": ("complex", a) for i, a in enumerate(amplitudes)})
            else:
                raise Unsupported("Rocq export supports one- and two-qubit state parameters")
        self.scalars = _Scalar(self.symbols)
        self.matrices = []
        self.matrix_names = {}
        self.local_gate_names = {}

    def expression(self, node):
        kind = node["kind"]
        if kind == "var":
            name = node["name"]
            if name not in self.varnames:
                raise Unsupported(f"Undeclared classical export variable {name}")
            return "(e_var v_" + _ident(name) + ")"
        if kind == "bool":
            return "e_true" if node["value"] else "e_false"
        if kind == "int":
            return f"(e_int ({int(node['value'])})%Z)"
        args = node.get("args", [])
        if kind in ("le", "ge"):
            return self.expression({"kind": "not", "args": [{"kind": "gt" if kind == "le" else "lt", "args": args}]})
        if kind == "implies":
            return self.expression({"kind": "or", "args": [{"kind": "not", "args": [args[0]]}, args[1]]})
        if kind not in _FUNCTIONS:
            raise Unsupported(f"Unsupported classical operation for Rocq: {kind}")
        if kind in ("add", "mul", "and", "or") and len(args) != 2:
            if not args:
                return {"add": "(e_int 0%Z)", "mul": "(e_int 1%Z)", "and": "e_true", "or": "e_false"}[kind]
            if len(args) == 1:
                return self.expression(args[0])
            args = [args[0], {"kind": kind, "args": args[1:]}]
        arity = 1 if kind in ("neg", "not") else 3 if kind == "ite" else 2
        if len(args) != arity:
            raise Unsupported(f"Wrong arity for classical operation {kind}")
        return f"(e_app {_FUNCTIONS[kind]}%nat {_list([self.expression(a) for a in args])})"

    def boolean(self, node):
        kind, args = node["kind"], node.get("args", [])
        if kind == "bool":
            return "b_true" if node["value"] else "b_false"
        if kind == "var":
            self.expression(node)
            return f"(b_var v_{_ident(node['name'])})"
        if kind == "not":
            return f"(b_not {self.boolean(args[0])})"
        if kind in ("and", "or"):
            return _fold("b_" + kind, [self.boolean(a) for a in args], "b_true" if kind == "and" else "b_false")
        if kind in ("eq", "lt", "gt"):
            if len(args) != 2:
                raise Unsupported(f"Wrong arity for comparison {kind}")
            return f"(b_{kind} {self.expression(args[0])} {self.expression(args[1])})"
        if kind in ("le", "ge"):
            opposite = "gt" if kind == "le" else "lt"
            return f"(b_not (b_{opposite} {self.expression(args[0])} {self.expression(args[1])}))"
        return f"(b_eq {self.expression(node)} e_true)"

    def formula(self, record):
        return f"(f_bexp {self.boolean(record['ast'])})"

    def matrix(self, record, scalars=None):
        scalars = scalars or self.scalars
        key = (json.dumps(record, sort_keys=True), tuple(sorted(scalars.symbols.items())))
        if key in self.matrix_names:
            return self.matrix_names[key]
        rows, cols, entries = record["rows"], record["cols"], record["entries"]
        if rows != 2**self.n or cols != rows or len(entries) != rows or any(len(row) != cols for row in entries):
            raise Unsupported("Malformed global matrix in Rocq export")
        cases = []
        for i, row in enumerate(entries):
            for j, value in enumerate(row):
                if value != "Integer(0)":
                    cases.append(f"  | {i}%nat, {j}%nat => {scalars.entry(value)}")
        name = f"matrix_{len(self.matrices)}"
        self.matrix_names[key] = name
        self.matrices.append(f"Definition {name} : Square (2^dim) := fun i j =>\n  match i, j with\n" + "\n".join(cases) + "\n  | _, _ => C0\n  end.")
        return name

    def _embedded(self, local, targets):
        indices = [self.registers.index(q) for q in targets]
        if local["rows"] != 2**len(indices) or local["cols"] != local["rows"]:
            raise Unsupported("Gate matrix and target arity disagree")
        entries = []
        for row in range(2**self.n):
            line = []
            for col in range(2**self.n):
                unchanged = all(((row >> (self.n-1-k)) & 1) == ((col >> (self.n-1-k)) & 1)
                                for k in range(self.n) if k not in indices)
                r = sum(((row >> (self.n-1-k)) & 1) << (len(indices)-1-i) for i, k in enumerate(indices))
                c = sum(((col >> (self.n-1-k)) & 1) << (len(indices)-1-i) for i, k in enumerate(indices))
                line.append(local["entries"][r][c] if unchanged else "Integer(0)")
            entries.append(line)
        return {"rows": 2**self.n, "cols": 2**self.n, "entries": entries}

    def _sympy_matrix(self, matrix):
        return {"rows": matrix.rows, "cols": matrix.cols,
                "entries": [[sp.srepr(matrix[i,j]) for j in range(matrix.cols)] for i in range(matrix.rows)]}

    def quantum(self, record):
        if "cases" not in record:
            raise Unsupported("Indexed quantum predicates require a separate Rocq array formalization")
        parts = []
        for case in record["cases"]:
            matrix = self.matrix(self.c["matrices"][case["matrix"]])
            atom = f"(q_sym (fun _ => Some {matrix}) [])"
            parts.append(f"(q_cond {self.formula(case['condition'])} {atom})")
        return _fold("q_add", parts, "q_zero")

    def assertion(self, record):
        return f"(mk_assertion (f_and domains {self.formula(record['classical'])}) {self.quantum(record['quantum'])})"

    def register(self, name):
        if name not in self.registers:
            raise Unsupported(f"Unknown register {name}")
        return f"(r_qvar (qv_name q_{_ident(name)}))"

    def parameter(self, record):
        if record.get("kind") == "phase":
            if record["name"] not in self.phases:
                raise Unsupported("Unknown gate phase parameter")
            return f"(e_val (v_real angle_{_ident(record['name'])}))"
        return self.expression(record["ast"])

    def block(self, commands):
        parts = []
        for command in commands:
            kind = command["kind"]
            if kind == "skip":
                part = "l_skip"
            elif kind == "assign":
                part = f"(l_assign v_{_ident(command['target'])} {self.expression(command['value']['ast'])})"
            elif kind == "gate":
                params = _list([self.parameter(p) for p in command["parameters"]])
                regs = _list([self.register(q) for q in command["targets"]])
                part = f"(l_ugate u_{_ident(command['name'])} {params} {regs})"
            elif kind == "measure":
                part = f"(l_meas v_{_ident(command['target'])} 0%nat [{self.register(command['qubit'])}])"
            elif kind == "reset":
                part = f"(l_init {self.register(command['qubit'])})"
            elif kind == "if":
                part = f"(l_if {self.boolean(command['condition']['ast'])} {self.block(command['then'])} {self.block(command['else'])})"
            else:
                raise Unsupported(f"Unsupported Rocq command: {kind}")
            parts.append(part)
        return _fold("l_seq", parts, "l_skip")

    def tree_block(self, command):
        if command["kind"] == "seq":
            return f"(l_seq {self.tree_block(command['left'])} {self.tree_block(command['right'])})"
        return self.block([command])

    def commands(self):
        def walk(commands):
            for c in commands:
                yield c
                if c["kind"] == "if":
                    yield from walk(c["then"])
                    yield from walk(c["else"])
        for p in self.p["processes"]:
            yield from walk(p["initialization"]["ast"])
            for b in p["branches"]:
                yield from walk(b["body"]["ast"])

    def operators(self, gate_names):
        # Local gates are lifted by the shared padding interpretation. Its
        # unitarity, completeness and commutation theorem is independent of
        # every input program and avoids global literal-matrix assumptions.
        families = {f["name"]: f for f in self.p["gate_families"]}
        cases = []
        for index, name in enumerate(gate_names):
            controlled = "true" if name == "CNOT" else "false"
            if name in ("H", "X", "Z", "CNOT"):
                local = {"H": "hadamard", "X": "σx", "Z": "σz", "CNOT": "σx"}[name]
                value = f"(fun vs => match vs with [] => {local} | _ => I 2 end)"
            elif name == "R":
                value = "(fun vs => match vs with [v_real angle] => phase_shift angle | _ => I 2 end)"
            elif name in families:
                value = "I 2"
                for choice in reversed(families[name]["cases"]):
                    record = self.c["matrices"][choice["matrix"]]
                    if record["rows"] != 2 or record["cols"] != 2:
                        raise Unsupported("Gate-family cases must be two-dimensional")
                    matrix = "local_gate_" + str(len(self.matrices))
                    self.local_gate_names[(name, choice["selector"])] = matrix
                    entries = [f"  | {i}%nat, {j}%nat => {self.scalars.entry(entry)}"
                               for i, row in enumerate(record["entries"])
                               for j, entry in enumerate(row) if entry != "Integer(0)"]
                    self.matrices.append(f"Definition {matrix} : Square 2 := fun i j => match i,j with\n" +
                                         "\n".join(entries) + "\n  | _,_ => C0 end.")
                    value = f"if Z.eqb selector ({choice['selector']})%Z then {matrix} else {value}"
                value = f"(fun vs => match vs with [v_int selector] => {value} | _ => I 2 end)"
            else:
                raise Unsupported(f"No concrete Rocq operator translation for gate {name}")
            cases.append(f"  | {index}%nat => mk_vl_gate {controlled} {value}")
        definitions = "Definition gate_definitions (u : usym) : vl_gate_definition :=\n  match u with\n" + "\n".join(cases) + "\n  | _ => mk_vl_gate false (fun _ => I 2)\n  end."
        position = "Definition position (q : qvar) : nat := match q with qv_name k => (k mod dim)%nat | qv_cell _ _ => 0%nat end."
        return [position, definitions,
                "Definition gates := vl_gates dim position gate_definitions.",
                "Definition measurements := vl_measurements dim position.",
                "Definition sigma : interp dim := mk_interp dim functions relations position gates measurements."]

    def display_block(self, commands):
        parts = []
        for command in commands:
            kind = command["kind"]
            if kind == "skip":
                part = "skip"
            elif kind == "assign":
                part = f"v_{_ident(command['target'])} := {self.expression(command['value']['ast'])}"
            elif kind == "gate":
                registers = _list([self.register(q) for q in command["targets"]])
                args = _list([self.parameter(p) for p in command["parameters"]])
                part = f"u_{_ident(command['name'])} @ {args} @ {registers}"
            elif kind == "measure":
                part = f"v_{_ident(command['target'])} <- (0%nat) @ [{self.register(command['qubit'])}]"
            elif kind == "reset":
                part = f"init {self.register(command['qubit'])}"
            elif kind == "if":
                part = (f"if {self.boolean(command['condition']['ast'])} then " + self.display_block(command["then"]) +
                        " else " + self.display_block(command["else"]) + " fi")
            else:
                raise Unsupported(f"Unsupported display command {kind}")
            parts.append(part)
        return ";\n    ".join(parts) if parts else "skip"

    def render(self):
        spec, rule = self.c["specification"], self.c["rule"]
        case, theorem = {
            "RSP": ("rsp", "remote_state_preparation"),
            "Teleportation": ("tele", "teleportation"),
            "EntanglementSwapping": ("swap", "entanglement_swapping"),
            "NonlocalCNOT": ("cnot", "nonlocal_cnot"),
            "PhaseChoice": ("phase_choice", "phase_choice_correct"),
        }.get(self.p["name"], (_ident(self.p["name"]).lower(), _ident(self.p["name"]).lower() + "_correct"))
        gate_names = list(dict.fromkeys(c["name"] for c in self.commands() if c["kind"] == "gate"))
        channel_names = list(dict.fromkeys(b["action"]["channel"] for p in self.p["processes"] for b in p["branches"]))
        declarations = self.dimension_declarations()
        for prefix, names in (("v", [v["name"] for v in self.variables]), ("q", self.registers), ("u", gate_names), ("ch", channel_names)):
            declarations += [f"Definition {prefix}_{_ident(name)} : nat := {i}." for i, name in enumerate(names)]
        domains = []
        for variable in self.variables:
            if variable["domain"] is None:
                domains.append(self.natural_domain(variable))
                continue
            values = [{"kind": "bool" if type(v) is bool else "int", "value": v} for v in variable["domain"]]
            domains.append(_fold("b_or", [f"(b_eq (e_var v_{_ident(variable['name'])}) {self.expression(v)})" for v in values], "b_false"))
        domain = "Definition domains : formula := f_bexp " + _fold("b_and", domains, "b_true") + "."
        process_names, branches, process_defs = [], {}, []
        for process in self.p["processes"]:
            base = case + "_" + _ident(process["name"]).lower()
            members = []
            for branch in process["branches"]:
                a = branch["action"]
                channel = "ch_" + _ident(a["channel"])
                action = f"(c_send {channel} {self.expression(a['value']['ast'])})" if a["kind"] == "send" else f"(c_recv {channel} v_{_ident(a['target'])})"
                name = base + "_" + _ident(branch["name"])
                branches[(process["name"], branch["name"])] = name
                process_defs.append(f"Definition {name} : branch :=\n  mk_branch (mk_guard {self.boolean(branch['guard']['ast'])} {action})\n  <{{ {self.display_block(branch['body']['ast'])} }}>.")
                members.append(name)
            process_defs.append(f"Definition {base} : gproc :=\n  mk_gproc\n  <{{ {self.display_block(process['initialization']['ast'])} }}>\n  {_list(members)}.")
            process_names.append(base)
        process_defs += [f"Definition {case} : program :=\n  {_list(process_names)}.", f"Definition protocol := {case}."]
        operators = self.operators(gate_names) + ["Definition Sig := sigma."]
        assertions = [f"Definition {case}_pre : assertion dim :=\n  {self.assertion(spec['precondition'])}.",
                      f"Definition {case}_post : assertion dim :=\n  {self.assertion(spec['postcondition'])}."]
        mode = "Par" if rule == "Distributed" else "Tot"
        d = _Derivation(self, mode)
        self.derivation = d
        init_tree = _tree([_tree(p["initialization"]["ast"]) for p in self.p["processes"]])
        local_proofs, distributed = [], []
        if rule == "Local WP / Conseq":
            local_proofs.append(d.local(case + "_local", init_tree, case + "_pre", case + "_post", f"(init_block {case})"))
            subject = f"(init_block {case})"
        else:
            subject = case
            assertions += [f"Definition {case}_inv : assertion dim :=\n  {self.assertion(spec['invariant'])}.",
                           f"Definition theta := classical_part {case}_inv.",
                           f"Definition C_inv := quantum_part {case}_inv.",
                           f"Definition {case}_exit := mk_assertion (f_and theta (term_formula {case})) C_inv."]
            if mode == "Tot":
                assertions += [f"Definition {case}_rank : expr := {self.expression(spec['variant']['ast'])}.",
                               f"Definition fresh : var := {len(self.variables)}%nat."]
            local_proofs.append(d.local(case + "_initialization", init_tree, case + "_pre", case + "_inv", f"(init_block {case})"))
            preserves, decreases = [], []
            for index, pair in enumerate(self.p["pairs"]):
                left, right = pair["order"]
                actors = {pair["sender"]["process"]: pair["sender"], pair["receiver"]["process"]: pair["receiver"]}
                a, b = actors[left], actors[right]
                bra, brb = branches[(left, a["branch"])], branches[(right, b["branch"])]
                x = "v_" + _ident(pair["receiver"]["target"])
                e = self.expression(pair["sender"]["value"]["ast"])
                label = f"{case}_pair_{index}"
                effect = {"kind": "assign", "target": pair["receiver"]["target"], "value": pair["sender"]["value"]}
                command = {"kind": "seq", "left": effect, "right": {"kind": "seq", "left": _tree(a["body"]["ast"]), "right": _tree(b["body"]["ast"])}}
                assertions += [f"(* {pair['label']} *)\nDefinition {label} := comm_block {bra} {brb} {x} {e}.",
                               f"Definition {label}_pre : assertion dim := mk_assertion (pair_guard theta {bra} {brb}) C_inv."]
                local_proofs.append(d.local(label + "_preserves", command, label + "_pre", case + "_inv", label))
                preserves.append(label + "_preserves")
                if mode == "Tot":
                    assertions += [f"Definition {label}_rank_pre : assertion dim := mk_assertion (f_and (pair_guard theta {bra} {brb}) (f_eq {case}_rank (e_var fresh))) q_id.",
                                   f"Definition {label}_rank_post : assertion dim := mk_assertion (f_bexp (b_lt {case}_rank (e_var fresh))) q_id."]
                    local_proofs.append(d.local(label + "_decreases", command, label + "_rank_pre", label + "_rank_post", label, quantitative=False))
                    decreases.append(label + "_decreases")
            def pairs_proof(name, post, methods):
                choices = " | ".join("exact " + m for m in methods) or "contradiction"
                return f'''Lemma {name} : forall i j bra brb x e,
  matching_pair {case} i j bra brb x e ->
  {post}.
Proof.
  intros i j bra brb x e Hpair.
  unfold {case}, {', '.join(process_names)} in Hpair.
  inversion Hpair; subst; clear Hpair.
  repeat first
  [ progress cbn [nth_error p_loop eff br_act br_guard g_act {" ".join(branches.values())}] in *
  | match goal with H : nth_error ?xs ?k = Some _ |- _ => is_var k; destruct k end
  | match goal with H : Some _ = Some _ |- _ => inversion H; clear H; subst end
  | rewrite Nat.eqb_refl in *
  | discriminate
  | lia ].
  all: first [ {choices} ].
Qed.
'''
            distributed += [pairs_proof(case + "_preservation", f"Sig ⊢ {{{{ mk_assertion (pair_guard theta bra brb) C_inv }}}} comm_block bra brb x e {{{{ {case}_inv }}}}", preserves)]
            if mode == "Tot":
                distributed += [pairs_proof(case + "_decrease", f"Sig ⊢ {{{{ mk_assertion (f_and (pair_guard theta bra brb) (f_eq {case}_rank (e_var fresh))) q_id }}}} comm_block bra brb x e {{{{ mk_assertion (f_bexp (b_lt {case}_rank (e_var fresh))) q_id }}}}", decreases)]
        interpretation = d.require(case + "_interpretation", "wf_interp Sig", "Prove concrete gates, measurements and locality are well formed.")
        program_wf = None if rule == "Local WP / Conseq" else d.require(case + "_program", f"well_formed {case} /\\ separated Sig {case}", "Prove process ownership, channels and distinct register positions.")
        if rule == "Local WP / Conseq":
            derivation_body = f"exact {case}_local."
        else:
            inv_wf = d.wf(case + "_inv", case + "_invariant")
            post_wf = d.wf(case + "_post", case + "_postcondition")
            exit_fact = d.require(case + "_exit", f"entails Sig {case}_exit {case}_post", "Prove that invariant and termination imply the requested postcondition.")
            if mode == "Tot":
                nonnegative = d.require(case + "_nonnegative", f"forall s, holds Sig s theta -> exists z, eval Sig s {case}_rank = v_int z /\\ (0 <= z)%Z", "Prove the integer ranking expression is nonnegative under the invariant.")
                deadlock = d.require(case + "_no_deadlock", f"forall s, holds Sig s theta -> no_pair_enabled Sig {case} s -> holds Sig s (term_formula {case})", "Prove absence of deadlock under the invariant.")
                freshness = f'''Lemma {case}_rank_fresh :
  ~ In fresh (formula_vars theta ++ expr_vars {case}_rank ++ program_cv {case}).
Proof. vm_compute. intuition congruence. Qed.
'''
                distributed.insert(0, freshness)
                distributed_rule = f'''eapply Distributed_tot with (t := {case}_rank) (ξ := fresh).
    + {d.use(inv_wf)}
    + exact {case}_rank_fresh.
    + {d.use(nonnegative)}
    + {d.use(deadlock)}
    + exact {case}_initialization.
    + exact {case}_preservation.
    + exact {case}_decrease.'''
            else:
                distributed_rule = f'''eapply Distributed.
    + {d.use(inv_wf)}
    + exact {case}_initialization.
    + exact {case}_preservation.'''
            derivation_body = f'''eapply Conseq_prog with (Γ := {case}_pre) (Δ := {case}_exit).
  - {d.use(post_wf)}
  - apply entails_self.
  - unfold {case}_exit.
    {distributed_rule}
  - {d.use(exit_fact)}'''
        judgment = "" if rule == "Local WP / Conseq" else mode + " "
        derivable = f'''Lemma {case}_derivable :
  Sig ⊢ {judgment}{{{{ {case}_pre }}}} {subject} {{{{ {case}_post }}}}.
Proof.
  {derivation_body}
Qed.
'''
        if rule == "Local WP / Conseq":
            semantic, soundness = ("seq_valid_par", "soundness_seq_par") if mode == "Par" else ("seq_valid_tot", "soundness_seq_tot")
            program_steps = ""
        else:
            semantic, soundness = ("valid_par", "soundness_par") if mode == "Par" else ("valid_tot", "soundness_tot")
            program_steps = "\n  - exact (proj1 Hprogram).\n  - exact (proj2 Hprogram)."
        program_fact = "" if program_wf is None else f"""assert (Hprogram : well_formed {case} /\\ separated Sig {case}).
  {{ {d.use(program_wf).replace(chr(10), chr(10) + '    ')} }}
  """
        conclusion = f'''Theorem {theorem} :
  {semantic} Sig {case}_pre {subject} {case}_post.
Proof.
  {program_fact}eapply {soundness}.
  - {d.use(interpretation)}
  - exact {case}_standard_relations.{program_steps}
  - exact {case}_derivable.
Qed.
'''
        fields = []
        for field, proposition, explanation in d.conditions:
            fields.append(f"  (* PENDING: {explanation} *)\n  {field} :\n    {proposition}")
        pending = (f"(* This record has NOT been proved or instantiated. The lemmas and final\n"
                   f"   theorem below explicitly depend on a value of it. *)\n"
                   f"Record {case}_obligations : Prop := {{\n" + ";\n".join(fields) + "\n}.")
        open_goal = f'''(* The remaining work, exposed as actual Rocq goals. No admitted proofs. *)
Goal {case}_obligations.
Proof.
  constructor.
  Show.
Abort.
'''
        name = "VeriLocQ_" + _ident(self.p["name"])
        header = f'''(* Generated case study for VerifiedQC/LocQHL.
   STATUS: INCOMPLETE. The final theorem depends on {case}_obligations.
   Seq, Assign, Unitary, Init, Skip, If and distributed-rule applications
   are generated. Unproved case-specific conditions are explicit inputs.
   Python PASSED is never a Rocq proof.
*)
From Stdlib Require Import Reals.Reals Reals.Nsatz ZArith.ZArith Lists.List Bool.Bool Lia.
From QuantumLib Require Import Matrix Quantum Complex Pad.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics
  WellFormed Assertions Rules TraceFacts Soundness SoundnessFacts.
Import ListNotations.
Local Open Scope R_scope.
Open Scope com_scope.
Module {name}.
Section Parameters.
'''
        standard = f'''Lemma {case}_standard_relations : standard_rels Sig.
Proof. repeat split; reflexivity. Qed.'''
        return "\n\n".join([header, "(* Names *)", *declarations, *self.context,
                              "(* Program *)", *process_defs,
                              "(* Concrete operators and assertion interpretation *)", _SUPPORT,
                              (Path(__file__).parent / "proofs" / "interpretation.v.inc").read_text() if not self.indexed else "",
                              (Path(__file__).parent / "proofs" / "finite_rules.v.inc").read_text(), domain,
                              *self.matrices, *operators,
                              "(* Specification and invariant *)", *assertions,
                              "(* Intermediate assertions for the local rule derivations *)", *d.cuts,
                              pending, standard,
                              "Section Derivation.\nContext (remaining : " + case + "_obligations).",
                              "(* Local derivations *)", *local_proofs,
                              "(* Distributed derivation *)", *distributed, derivable,
                              "(* Correctness via soundness *)", conclusion,
                              "End Derivation.", self.closing(case, theorem, d, open_goal), "End Parameters.", f"End {name}."]) + "\n"

    def dimension_declarations(self):
        return [f"Definition dim : nat := {self.n}."]

    def natural_domain(self, variable):
        lower = self.p.get("proof_parameters", {}).get(variable["name"], 0)
        return f"(b_rel 3%nat [e_var v_{_ident(variable['name'])}; e_int ({lower})%Z])"

    def closing(self, case, theorem, derivation, open_goal):
        return open_goal

def rocq_goals(certificate):
    """Return a self-contained .v goal file importing LocQHL's real Core."""
    if certificate.get("specification", {}).get("indexed"):
        from .rocq_indexed import IndexedPrinter
        return IndexedPrinter(certificate).render()
    return _Printer(certificate).render()


def save_rocq_goals(certificate, path):
    """Write only after the entire translation succeeds."""
    source = rocq_goals(certificate)
    Path(path).write_text(source, encoding="utf-8")


def check_rocq_goals(path, repository, *, cache_dir=None):
    """Build an isolated copy of LocQHL and type-check a generated goal file.

    Does not write into the supplied repository. The cache is invalidated by
    source or compiler changes. Success says goals are well-typed, not proved.
    """
    path, repository = Path(path).resolve(), Path(repository).expanduser().resolve()
    if not (repository / "Core" / "Rules.v").is_file() or not (repository / "_CoqProject").is_file():
        raise Unsupported(f"Not a LocQHL source repository: {repository}")
    rocq = shutil.which("rocq")
    if not rocq:
        raise Unsupported("Rocq is not installed or not on PATH")
    version = subprocess.run([rocq, "--version"], capture_output=True, text=True, check=True).stdout
    digest = hashlib.sha256(version.encode())
    # Only the Rocq development counts: VeriLocQ itself lives under tools/,
    # together with this cache, and must not invalidate it.
    rocq_sources = [v for v in repository.rglob("*.v")
                    if not {"tools", ".git", ".runtime"} & set(v.relative_to(repository).parts)]
    for source in sorted([*rocq_sources, repository / "_CoqProject", repository / "Makefile"]):
        digest.update(str(source.relative_to(repository)).encode())
        digest.update(source.read_bytes())
    cache = Path(cache_dir) if cache_dir is not None else Path(__file__).resolve().parents[1] / ".runtime" / "rocq"
    build = cache / digest.hexdigest()[:20]
    core = build / "repo"
    build.mkdir(parents=True, exist_ok=True)
    marker = build / "built"
    if not marker.is_file():
        if core.exists():
            shutil.rmtree(core)
        shutil.copytree(repository, core, ignore=shutil.ignore_patterns(".git", ".agents", ".codex", ".runtime", "tools", ".venv"))
        result = subprocess.run(["make", "-j2"], cwd=core, capture_output=True, text=True)
        log = build / "build.log"
        log.write_text(result.stdout + result.stderr, encoding="utf-8")
        if result.returncode:
            raise Unsupported(f"LocQHL build failed; see {log}\n{result.stderr[-1200:]}")
        marker.write_text(version, encoding="utf-8")
    goals = build / "goals"
    goals.mkdir(exist_ok=True)
    target = goals / path.name
    shutil.copyfile(path, target)
    command = [rocq, "compile", "-R", str(core / "third_party" / "QuantumLib"), "QuantumLib",
               "-Q", str(core / "Core"), "Locqhl.Core",
               "-Q", str(core / "CaseStudies"), "Locqhl.CaseStudies", str(target)]
    result = subprocess.run(command, capture_output=True, text=True)
    log = target.with_suffix(".log")
    log.write_text(result.stdout + result.stderr, encoding="utf-8")
    if result.returncode:
        raise Unsupported(f"Rocq goal type-check failed; see {log}\n{result.stderr[-1200:]}")
    displayed_goals = re.findall(r"^(\d+) goals?\b", result.stdout, re.M)
    return {"status": "GOALS_TYPECHECKED", "open_goals": sum(map(int, displayed_goals)),
            "pending_conditions": target.read_text().count("(* PENDING:"),
            "proof_complete": False, "rocq": version.splitlines()[0], "log": str(log)}


def main():
    parser = argparse.ArgumentParser(description="Export a VeriLocQ JSON certificate as open LocQHL goals")
    parser.add_argument("certificate", type=Path)
    parser.add_argument("-o", "--output", type=Path, required=True)
    parser.add_argument("--check", action="store_true", help="Type-check open goals using an isolated LocQHL build")
    parser.add_argument("--auto", action="store_true", help="Synthesize general proofs and check each with Rocq")
    parser.add_argument("--complete", action="store_true",
                        help="Indexed programs: export a complete proof for every number of attempts and check it with Rocq")
    parser.add_argument("--repo", type=Path, default=Path.home() / "LocQHL")
    parser.add_argument("--timeout", type=float, default=180, help="Seconds per automatic proof attempt (default: 180)")
    args = parser.parse_args()
    try:
        if args.complete:
            from .rocq_indexed_complete import save_rocq_complete
            result = save_rocq_complete(json.loads(args.certificate.read_text()), args.output, args.repo)
            print(json.dumps(result, indent=2))
            return 0 if result["proof_complete"] else 1
        if args.auto:
            from .rocq_auto import save_rocq_auto
            result = save_rocq_auto(json.loads(args.certificate.read_text()), args.output, args.repo, timeout=args.timeout)
            print(json.dumps(result, indent=2))
            return 0 if result["proof_complete"] else 1
        save_rocq_goals(json.loads(args.certificate.read_text()), args.output)
        if args.check:
            print(json.dumps(check_rocq_goals(args.output, args.repo), indent=2))
    except (Unsupported, ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        parser.exit(2, f"Rocq export failed: {error}\n")
    print(f"Open goals saved to {args.output}; these are not completed Rocq proofs.")


if __name__ == "__main__":
    raise SystemExit(main())
