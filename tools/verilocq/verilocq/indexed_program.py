"""Input-driven indexed programs and quantum specifications.

No protocol roles, outcome convention or target state is selected here.
The checker supports exact local matrices and the indexed kernel's proof rules.
Unsupported mathematical goals remain incomplete, with the derivation retained.
"""

import ast
from copy import deepcopy
from dataclasses import dataclass, field, replace

import sympy as sp
import z3

from . import hoare as h, indexed as ix
from .syntax import Program, Unsupported
from .verifier import Report, Obligation
from .derivation import ProofPlan


@dataclass(frozen=True)
class NaturalVariable:
    name: str
    owner: str
    domain: None = None

    @property
    def symbol(self):
        return z3.Int(self.name)

    def admits(self, value):
        return value >= 0


@dataclass(frozen=True)
class IndexedProgram(Program):
    counters: dict = field(default_factory=dict)
    proof_parameters: dict = field(default_factory=dict)

    @property
    def domains(self):
        return z3.And(*(v.symbol >= self.proof_parameters.get(v.name, 0)
                        if v.domain is None else v.admits(v.symbol) for v in self.variables))

    def validate(self):
        # Reuse all ownership, channel, gate and expression checks. The finite
        # proxy changes only the declaration checks, never execution or proofs.
        executable = tuple(v for v in self.variables if v.name not in self.proof_parameters)
        from .syntax import Variable
        proxy = replace(self, variables=tuple(Variable(v.name, v.owner, (0, 1))
                                              if v.domain is None else v for v in executable))
        Program.validate(proxy)
        if len(self.varmap) != len(self.variables):
            raise Unsupported("Duplicate indexed variable or proof parameter")
        if set(self.counters) != set(self.registers):
            raise Unsupported("Declare a current index for every quantum array")
        for q, name in self.counters.items():
            var = self.varmap.get(name)
            owner = next(p.name for p in self.processes if q in p.qubits)
            if var is None or var.owner != owner or var.domain is not None:
                raise Unsupported("Each array index must be a local natural variable")


@dataclass(frozen=True)
class PredicateDefinition:
    parameters: tuple
    body: str


@dataclass
class IndexedDefinitions:
    """Explicit specification environment, supplied with verify(definitions=...).

    Matrix factors follow ``registers`` order. Families are typed IndexedFamily
    values, not names recognized by the verifier. Predicate bodies use I, Zero,
    choose(condition, yes, no), tensor, identity(lo,hi), local(name,index),
    registered family calls, and other declared predicate calls.
    """
    registers: tuple
    counters: dict
    matrices: dict
    parameters: dict = field(default_factory=dict)
    families: tuple = ()
    predicates: dict = field(default_factory=dict)

    def validate(self):
        if not self.registers or len(set(self.registers)) != len(self.registers):
            raise Unsupported("Declare distinct array factors in tensor order")
        if any(type(v) is not int or v < 0 for v in self.parameters.values()):
            raise Unsupported("Proof parameter lower bounds must be natural integers")
        kernel = ix.Kernel(self.matrices)
        if kernel.dimension != 2 ** len(self.registers):
            raise Unsupported("Local matrices must match the declared array-factor order")
        names = [f.name for f in self.families] + list(self.predicates)
        reserved = {"I", "Zero", "choose", "tensor", "identity", "local", "add", "product"}
        if len(set(names)) != len(names) or set(names) & reserved:
            raise Unsupported("Quantum definition names must be distinct and not reserved")
        for definition in self.predicates.values():
            if not isinstance(definition, PredicateDefinition) or len(set(definition.parameters)) != len(definition.parameters):
                raise Unsupported("Invalid predicate definition")

    def compile(self, source, symbols):
        from .frontend import _formula, SourceError
        families = {f.name: f for f in self.families}

        def classical(node, env):
            text = node.value if isinstance(node, ast.Constant) and isinstance(node.value, str) else ast.unparse(node)
            return _formula(text, env)

        def index(node, env):
            return h.symbolic(classical(node, env))

        def term(value):
            if not isinstance(value, h.Formula) or value.kind != "indexed":
                raise SourceError("Tensor operands must be indexed operator terms")
            return value.args[0]

        def build(node, env, stack=()):
            if isinstance(node, ast.Name) and node.id in ("I", "Zero"):
                return h.I if node.id == "I" else h.ZERO
            if not isinstance(node, ast.Call) or not isinstance(node.func, ast.Name) or node.keywords:
                raise SourceError("Unsupported indexed predicate syntax")
            name, args = node.func.id, node.args
            if name in self.predicates:
                definition = self.predicates[name]
                if name in stack or len(stack) >= 32 or len(args) != len(definition.parameters):
                    raise SourceError("Recursive macro or wrong predicate arity")
                bindings = {p: classical(a, env) for p, a in zip(definition.parameters, args)}
                # Lexical scope: a definition can only use its explicit arguments.
                return build(ast.parse(definition.body, mode="eval").body, bindings, (*stack, name))
            if name in families and len(args) == 2:
                return h.leaf(families[name](*(index(a, env) for a in args)))
            if name == "choose" and len(args) == 3:
                return h.choose(classical(args[0], env), build(args[1], env, stack), build(args[2], env, stack))
            if name == "identity" and len(args) == 2:
                return h.leaf(ix.identity(*(index(a, env) for a in args)))
            if name in ("local", "product") and len(args) == (2 if name == "local" else 3):
                if not isinstance(args[0], ast.Constant) or args[0].value not in self.matrices:
                    raise SourceError("Unknown local matrix definition")
                constructor = ix.local if name == "local" else ix.tensor_product
                return h.leaf(constructor(args[0].value, *(index(a, env) for a in args[1:])))
            if name == "tensor" and args:
                return h.leaf(ix.tensor(*(term(build(a, env, stack)) for a in args)))
            if name == "add" and len(args) == 2:
                return h.plus(*(build(a, env, stack) for a in args))
            raise SourceError(f"Unknown indexed predicate or wrong arity: {name}")

        try:
            return build(ast.parse(source.strip(), mode="eval").body, symbols)
        except (SyntaxError, TypeError, ValueError) as error:
            raise SourceError(f"Invalid indexed predicate: {error}") from error


def verify_indexed(triple, invariant, decreases, definitions):
    from .frontend import _assertion_spec, _formula, HoareReport, SourceError
    if not isinstance(definitions, IndexedDefinitions):
        raise SourceError("Indexed programs require explicit IndexedDefinitions via definitions=...")
    definitions = deepcopy(definitions)
    if invariant is None or decreases is None:
        raise SourceError("Supply an invariant and ranking function for an indexed loop")
    definitions.validate()
    schema = triple.protocol._lower(indexed=definitions)
    symbols = {v.name: v.symbol for v in schema.variables}
    def assertion(spec):
        spec = _assertion_spec(spec)
        return h.Assertion(_formula(spec.classical, symbols), definitions.compile(spec.quantum, symbols))
    pre, inv, post = assertion(triple.pre), assertion(invariant), assertion(triple.post)
    rank = _formula(decreases, symbols)
    schema.validate_expr(rank)
    if not z3.is_int(rank):
        raise SourceError("A ranking function must have integer type")
    layout = h.Layout(schema, definitions.counters)
    proof = h.prove_distributed(schema, layout, pre, inv, post, rank)
    report = Report(schema.name, "total correctness, symbolic indexed arrays", backend=schema,
                    specification={"pre": pre, "invariant": inv, "post": post, "variant": rank,
                                   "indexed_definitions": definitions, "hoare_proof": proof})
    evidence = None
    try:
        if (not isinstance(proof, h.Proof) or proof.block is not schema
                or not h.same(proof.pre, pre) or not h.same(proof.post, post)):
            raise Unsupported("Hoare proof does not match the requested program and specification")
        quantum = h.QuantumChecker(schema, ix.Kernel(definitions.matrices), definitions.families)
        for family in definitions.families:
            induction = ix.effect_induction(family, quantum.kernel)
            if not isinstance(induction, ix.Induction) or induction.family != family:
                raise Unsupported("The induction proof does not establish the requested family")
            induction_evidence = ix.IndexedEvidence(quantum.kernel, induction, (family.start >= 0, family.start < family.end))
            induction_evidence.check()
            report.obligations.append(Obligation(f"Effect bound: {family.name}", "indexed induction", "PASSED",
                                                evidence=induction_evidence))
        checker = h.RuleChecker(schema, layout, quantum)
        evidence = h.Evidence(checker, proof, ())
        evidence.check()
        obligation = Obligation("Input Hoare derivation", "Hoare proof replay", "PASSED", evidence=evidence)
    except Unsupported as error:
        obligation = Obligation("Input Hoare derivation", "Hoare proof replay", "INCOMPLETE",
                                detail=str(error))
    report.obligations.append(obligation)
    report.derivation = ProofPlan("Distributed-tot", "input-driven indexed Hoare rules", report)
    return HoareReport(triple, report)
