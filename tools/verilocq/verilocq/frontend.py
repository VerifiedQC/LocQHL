"""Paper-style source language. Solver expressions stay behind this boundary.

Parsing never calls eval/exec. Protocol source lowers to the existing typed
command objects; assertions lower to exact effects and solver expressions.
The same source displayed in the Notebook is the source actually checked.
"""

import ast
from dataclasses import dataclass
from html import escape
import re
from textwrap import dedent

import sympy as sp
import z3
from z3.z3util import get_vars

from . import syntax as ir
from .quantum import (Assertion, BELL, Effect, GATES, clean, embed, evaluate,
                      gate_matrix, phase_symbol, projector, state_projector)
from .verifier import Report, check_implication, states, verify_distributed
from .derivation import ProofPlan, ProofView


class SourceError(ir.Unsupported):
    """An invalid or unsupported construct in the user-facing source language."""


def _matrix_literal(source):
    """Read exact one-qubit gate expressions without Python/SymPy string eval."""
    from .quantum import I2

    def read(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return sp.Integer(node.value)
        if isinstance(node, ast.Name) and node.id in {"I", "X", "Z", "H", "i"}:
            return {"I": I2, "i": sp.I, **GATES}[node.id]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -read(node.operand)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "sqrt" and len(node.args) == 1 and not node.keywords:
            value = read(node.args[0])
            if not isinstance(value, sp.Expr) or value.free_symbols:
                raise SourceError("sqrt requires an exact scalar")
            return sp.sqrt(value)
        if isinstance(node, ast.BinOp):
            a, b = read(node.left), read(node.right)
            if isinstance(node.op, ast.Add):
                return a + b
            if isinstance(node.op, ast.Sub):
                return a - b
            if isinstance(node.op, ast.Mult):
                return a * b
            if isinstance(node.op, ast.Div) and isinstance(b, sp.Expr) and b != 0:
                return a / b
        raise SourceError("Gate cases use exact integers/fractions, sqrt(...), i, I, X, Z and H")

    try:
        result = read(ast.parse(source, mode="eval").body)
        if not isinstance(result, sp.MatrixBase) or result.shape != (2, 2):
            raise SourceError("A gate case must define a 2x2 matrix")
        return clean(result)
    except (SyntaxError, TypeError, ValueError) as error:
        if isinstance(error, SourceError):
            raise
        raise SourceError(f"Invalid exact gate expression: {error}") from None


# The explicit alternatives below also preserve token offsets for source errors.
_TOKEN = re.compile(r"\s+|\#[^\n]*|<=>|=>|:=|->|\[\]|\|\||\.\.|<=|>=|!=|==|\*\*|[A-Za-z_][A-Za-z_0-9]*|\d+|[^\s]")


class Tokens:
    def __init__(self, source):
        self.source = source
        self.items = [(m.group(), m.start()) for m in _TOKEN.finditer(source)
                      if not m.group().isspace() and not m.group().startswith("#")]
        self.index = 0

    @property
    def peek(self):
        return self.items[self.index][0] if self.index < len(self.items) else "<end>"

    def error(self, message):
        offset = self.items[self.index][1] if self.index < len(self.items) else len(self.source)
        line = self.source.count("\n", 0, offset) + 1
        column = offset - self.source.rfind("\n", 0, offset)
        return SourceError(f"{message} at line {line}, column {column} (found {self.peek!r})")

    def pop(self, expected=None):
        value = self.peek
        if value == "<end>" or (expected is not None and value != expected):
            raise self.error(f"Expected {expected or 'another token'}")
        self.index += 1
        return value

    def accept(self, value):
        if self.peek == value:
            self.index += 1
            return True
        return False

    def identifier(self):
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", self.peek):
            raise self.error("Expected an identifier")
        return self.pop()

    def through(self, stops):
        start = self.index
        depth = 0
        while self.peek != "<end>":
            token = self.peek
            if depth == 0 and token in stops:
                break
            if token in ("(", "[", "{"):
                depth += 1
            elif token in (")", "]", "}"):
                depth -= 1
                if depth < 0:
                    raise self.error("Unmatched delimiter")
            self.index += 1
        if self.index == start:
            raise self.error("Expected an expression")
        if depth:
            raise self.error("Unclosed expression delimiter")
        return " ".join(t for t, _ in self.items[start:self.index])


_PRECEDENCE = {"<=>": 10, "=>": 20, "or": 30, "and": 40,
               "=": 60, "==": 60, "!=": 60, "<": 60, "<=": 60, ">": 60, ">=": 60,
               "+": 70, "-": 70, "*": 80, "%": 80}


def _formula(source, symbols):
    """Parse classical notation, including implication and Boolean indicators."""
    tokens = Tokens(source)

    def parse(minimum=0):
        token = tokens.pop()
        if token == "(":
            left = parse()
            tokens.pop(")")
        elif token == "[":
            inner = parse()
            tokens.pop("]")
            if not z3.is_bool(inner):
                raise tokens.error("An indicator [condition] requires a Boolean condition")
            left = z3.If(inner, 1, 0)
        elif token == "not":
            left = z3.Not(parse(50))
        elif token == "-":
            left = -parse(90)
        elif token in ("true", "false"):
            left = z3.BoolVal(token == "true")
        elif token.isdigit():
            left = z3.IntVal(int(token))
        elif token in symbols:
            left = symbols[token]
        else:
            raise tokens.error(f"Unknown variable or expression {token!r}")
        while tokens.peek in _PRECEDENCE and _PRECEDENCE[tokens.peek] >= minimum:
            operator = tokens.pop()
            level = _PRECEDENCE[operator]
            right = parse(level if operator == "=>" else level + 1)
            if operator == "<=>":
                if not (z3.is_bool(left) and z3.is_bool(right)):
                    raise tokens.error("Equivalence <=> requires two Boolean formulas")
                left = left == right
            elif operator in ("=", "=="):
                left = left == right
            elif operator == "!=":
                left = left != right
            elif operator == "=>":
                left = z3.Implies(left, right)
            elif operator == "and":
                left = z3.And(left, right)
            elif operator == "or":
                left = z3.Or(left, right)
            elif operator == "<":
                left = left < right
            elif operator == "<=":
                left = left <= right
            elif operator == ">":
                left = left > right
            elif operator == ">=":
                left = left >= right
            elif operator == "+":
                left = left + right
            elif operator == "-":
                left = left - right
            elif operator == "*":
                left = left * right
            elif operator == "%":
                left = left % right
        return left

    try:
        result = parse()
        if tokens.peek != "<end>":
            raise tokens.error("Unexpected expression token; use and/or/not and explicit parentheses")
        return result
    except z3.Z3Exception as error:
        raise SourceError(f"Invalid types in expression {source!r}: {error}") from None


@dataclass(frozen=True)
class _Cell:
    array: str
    index: str


def _classical_formula(source, backend):
    """Keep the paper's read-only phase-domain assumptions in source assertions.

    Only predicates decided by 0 <= alpha < 2*pi are eliminated. Conditions
    selecting a smaller angle interval are unsupported, since the unit-phase
    quantum backend does not relate such an interval to its complex symbol.
    """
    symbols = {v.name: v.symbol for v in backend.variables}
    parameters = getattr(backend, "parameters", ())
    if not parameters:
        return _formula(source, symbols)
    if "pi" in symbols or any(p.name == "pi" for p in parameters):
        raise SourceError("pi is reserved in specifications with phase parameters")
    phases = {p.name: z3.Real(p.name) for p in parameters}
    pi = z3.Real("pi")
    symbols.update(phases, pi=pi)
    formula = _formula(source, symbols)
    external = {p.name for p in parameters} | {"pi"}
    domain = z3.And(pi > 0, *(z3.And(a >= 0, a < 2*pi) for a in phases.values()))

    def reduce(node):
        variables = {str(v) for v in get_vars(node)}
        if not variables & external:
            return node
        if variables <= external and z3.is_bool(node):
            solver = z3.Solver()
            solver.set(timeout=10_000)
            solver.add(domain, z3.Not(node))
            if solver.check() == z3.unsat:
                return z3.BoolVal(True)
            solver = z3.Solver()
            solver.set(timeout=10_000)
            solver.add(domain, node)
            if solver.check() == z3.unsat:
                return z3.BoolVal(False)
            raise SourceError("Phase assertions support the declared 0 <= alpha < 2*pi domain, not angle-dependent restrictions")
        if not z3.is_bool(node):
            raise SourceError("Phase parameters cannot be mixed with finite classical arithmetic")
        return node.decl()(*(reduce(child) for child in node.children()))

    return z3.simplify(reduce(formula))


class _ProgramParser(Tokens):
    def __init__(self, source):
        super().__init__(source)
        self.variables = []
        self.references = []
        self.arrays = {}
        self.processes = []
        self.has_naturals = False
        self.parameters = []
        self.families = []
        self.states = []

    def name_list(self):
        result = [self.identifier()]
        while self.accept(","):
            result.append(self.identifier())
        return result

    def integer(self):
        sign = -1 if self.accept("-") else 1
        if not self.peek.isdigit():
            raise self.error("Expected an integer range bound")
        return sign * int(self.pop())

    def register(self):
        name = self.identifier()
        if self.accept("["):
            index = self.through({"]"})
            self.pop("]")
            return _Cell(name, index)
        return name

    def block(self, stops):
        commands = []
        while self.peek not in stops:
            if self.peek == "<end>":
                raise self.error(f"Expected one of {sorted(stops)}")
            if self.accept("if"):
                condition = self.through({"then"})
                self.pop("then")
                yes = self.block({"else", "fi"})
                no = self.block({"fi"}) if self.accept("else") else ()
                self.pop("fi")
                self.accept(";")
                commands.append(ir.If(condition, yes, no))
            elif self.accept("skip"):
                self.pop(";")
                commands.append(ir.Skip())
            elif self.peek in set(GATES) | {"R"} | {f.name for f in self.families}:
                gate = self.pop()
                parameters = ()
                if self.accept("("):
                    parameters = (self.through({")"}),)
                    self.pop(")")
                self.pop("[")
                targets = [self.register()]
                while self.accept(","):
                    targets.append(self.register())
                self.pop("]")
                self.pop(";")
                commands.append(ir.Gate(gate, tuple(targets), parameters))
            else:
                target = self.identifier()
                self.pop(":=")
                if self.accept("M"):
                    self.pop("[")
                    qubit = self.register()
                    self.pop("]")
                    commands.append(ir.Measure(target, qubit))
                elif self.accept("|"):
                    self.pop("0")
                    self.pop(">")
                    commands.append(ir.Reset(target))
                else:
                    commands.append(ir.Assign(target, self.through({";"})))
                self.pop(";")
        return tuple(commands)

    def process(self):
        self.pop("process")
        owner = self.identifier()
        self.pop("{")
        qubits = []
        while self.peek in ("qubit", "qubits", "array", "bit", "bool", "int", "nat", "phase"):
            kind = self.pop()
            declared = self.name_list()
            reserved = {"true", "false", "and", "or", "not", "if", "then", "else", "fi",
                        "do", "od", "skip", "program", "process", "reference", "in"}
            if reserved & set(declared):
                raise self.error("Declarations may not use language keywords as names")
            if kind in ("qubit", "qubits"):
                qubits.extend(declared)
            elif kind == "phase":
                self.parameters.extend(ir.PhaseParameter(name, owner) for name in declared)
            elif kind == "array":
                for name in declared:
                    if name in self.arrays:
                        raise self.error(f"Duplicate array {name}")
                    self.arrays[name] = owner
                    qubits.append(name)
            else:
                if kind == "nat":
                    from .indexed_program import NaturalVariable
                    self.has_naturals = True
                    self.variables.extend(NaturalVariable(name, owner) for name in declared)
                else:
                    domain = (0, 1) if kind == "bit" else (False, True)
                    if kind == "int":
                        self.pop("in")
                        first = self.integer()
                        self.pop("..")
                        last = self.integer()
                        if last < first or last - first > 255:
                            raise self.error("An integer declaration needs a finite range of at most 256 values")
                        domain = tuple(range(first, last + 1))
                    self.variables.extend(ir.Variable(name, owner, domain) for name in declared)
            self.pop(";")
        initialization = self.block({"do", "}"})
        branches = []
        if self.accept("do"):
            while self.accept("[]"):
                label = f"branch_{len(branches) + 1}"
                if self.index + 1 < len(self.items) and self.items[self.index + 1][0] == ":":
                    label = self.identifier()
                    self.pop(":")
                guard = self.through({";"})
                self.pop(";")
                channel = self.identifier()
                if self.accept("!"):
                    action = ir.Send(channel, self.through({"->"}))
                else:
                    self.pop("?")
                    action = ir.Receive(channel, self.identifier())
                self.pop("->")
                body = self.block({"[]", "od"})
                branches.append(ir.Branch(label, guard, action, body))
            self.pop("od")
            self.accept(";")
        self.pop("}")
        self.processes.append(ir.Process(owner, tuple(qubits), initialization, tuple(branches)))

    def parse(self):
        self.pop("program")
        program_name = self.identifier()
        self.pop("{")
        while self.peek in ("state", "reference", "gate"):
            if self.accept("state"):
                while True:
                    name = self.identifier()
                    qubits = 1
                    if self.accept("["):
                        qubits = self.integer()
                        self.pop("]")
                    self.states.append(ir.StateParameter(name, qubits))
                    if not self.accept(","):
                        break
                self.pop(";")
                continue
            if self.accept("reference"):
                self.references.extend(self.name_list())
                self.pop(";")
                continue
            self.pop("gate")
            name = self.identifier()
            self.pop("{")
            cases = []
            while self.peek != "}":
                selector = self.integer()
                self.pop(":")
                matrix = _matrix_literal(self.through({";"}))
                self.pop(";")
                cases.append((selector, matrix))
                if len(cases) > 64:
                    raise self.error("Gate families are limited to 64 exact cases")
            self.pop("}")
            self.families.append(ir.GateFamily(name, tuple(cases)))
        while self.peek == "process":
            self.process()
            if self.accept("||"):
                if self.peek != "process":
                    raise self.error("Expected a parallel process after ||")
            elif self.peek == "process":
                raise self.error("Separate parallel processes with ||")
        self.pop("}")
        if self.peek != "<end>":
            raise self.error("Unexpected text after the program")
        if not self.processes:
            raise self.error("A program needs at least one process")
        return program_name


class Protocol:
    def __init__(self, source):
        if not isinstance(source, str):
            raise SourceError("Define a program with a source string")
        self._source = dedent(source).strip()
        self._parsed = _ProgramParser(self.source)
        self.name = self._parsed.parse()

    @property
    def source(self):
        return self._source

    def __str__(self):
        return self.source

    __repr__ = __str__

    def _repr_html_(self):
        return f"<pre>{escape(self.source)}</pre>"

    def _lower(self, indexed=None):
        parsed = self._parsed
        if bool(parsed.arrays or parsed.has_naturals) != (indexed is not None):
            raise SourceError("Use verify(..., definitions=IndexedDefinitions(...)) for indexed programs")
        variables = list(parsed.variables)
        if indexed is not None:
            from .indexed_program import NaturalVariable
            variables.extend(NaturalVariable(name, "proof") for name in indexed.parameters)
            if parsed.references or parsed.parameters or parsed.states or parsed.families:
                raise SourceError("Indexed proofs currently support array cells and exact primitive gates")
            if set(parsed.arrays) != set(indexed.registers):
                raise SourceError("The quantum definition layout must contain exactly the program's arrays")
            if any(q not in parsed.arrays for p in parsed.processes for q in p.qubits):
                raise SourceError("Indexed programs currently require arrays for all quantum registers")
        if len({v.name for v in variables}) != len(variables):
            raise SourceError("Classical variable names must be unique across processes")
        symbols = {v.name: v.symbol for v in variables}
        arrays = {q: q for q in indexed.registers} if indexed is not None else {}

        def register(value, owner):
            if not isinstance(value, _Cell):
                if indexed is not None:
                    raise SourceError("Every quantum operation in an indexed program must use an array cell")
                return value
            if indexed is None or value.array not in arrays or parsed.arrays[value.array] != owner:
                raise SourceError(f"Unknown or nonlocal indexed register {value.array}")
            counter_name = indexed.counters.get(value.array)
            if counter_name not in symbols:
                raise SourceError(f"Missing declared index variable for {value.array}")
            counter = symbols[counter_name]
            if not z3.is_true(z3.simplify(_formula(value.index, symbols) == counter)):
                raise SourceError("The supported indexed fragment accesses each local array at its declared current counter")
            return arrays[value.array]

        def lower_block(block, owner):
            output = []
            for command in block:
                if isinstance(command, ir.Assign):
                    command = ir.Assign(command.target, _formula(command.value, symbols))
                elif isinstance(command, ir.If):
                    command = ir.If(_formula(command.condition, symbols),
                                    lower_block(command.then, owner), lower_block(command.otherwise, owner))
                elif isinstance(command, ir.Gate):
                    parameters = (command.parameters if command.name == "R" else
                                  tuple(_formula(p, symbols) for p in command.parameters))
                    command = ir.Gate(command.name, tuple(register(q, owner) for q in command.targets), parameters)
                elif isinstance(command, ir.Measure):
                    command = ir.Measure(command.target, register(command.qubit, owner))
                elif isinstance(command, ir.Reset) and indexed is not None:
                    raise SourceError("Indexed proof generation does not yet support reset")
                output.append(command)
            return tuple(output)

        processes = []
        for process in parsed.processes:
            branches = []
            for branch in process.branches:
                action = branch.action
                if isinstance(action, ir.Send):
                    action = ir.Send(action.channel, _formula(action.value, symbols))
                branches.append(ir.Branch(branch.name, _formula(branch.guard, symbols), action,
                                           lower_block(branch.body, process.name)))
            qubits = tuple(arrays[q] for q in process.qubits) if indexed is not None else process.qubits
            processes.append(ir.Process(process.name, qubits, lower_block(process.init, process.name), tuple(branches)))
        if indexed is not None:
            from .indexed_program import IndexedProgram
            result = IndexedProgram(self.name, tuple(variables), tuple(indexed.registers), tuple(processes),
                                    counters=dict(indexed.counters), proof_parameters=dict(indexed.parameters))
        else:
            registers = tuple(parsed.references) + tuple(q for p in processes for q in p.qubits)
            result = ir.Program(self.name, tuple(variables), registers, tuple(processes), tuple(parsed.references),
                                parameters=tuple(parsed.parameters), gate_families=tuple(parsed.families),
                                state_parameters=tuple(parsed.states))
        result.validate()
        return result


def program(source):
    """Define a protocol directly from paper-style source."""
    return Protocol(source)


@dataclass(frozen=True)
class AssertionSpec:
    classical: str
    quantum: str = "I"

    def __str__(self):
        return f"{{ {dedent(self.classical).strip()} ; {dedent(self.quantum).strip()} }}"

    __repr__ = __str__

    def _compile(self, backend):
        symbols = {v.name: v.symbol for v in backend.variables}
        classical = _classical_formula(self.classical, backend)
        quantum = _quantum_effect(self.quantum, backend, symbols)
        result = Assertion(classical, quantum)
        result.validate(backend)
        return result


def assertion(classical="true", quantum=None):
    """A cq-assertion written as a classical formula and a quantum predicate."""
    if isinstance(classical, str) and classical.strip().startswith("{"):
        if quantum is not None:
            raise SourceError("A braced assertion already contains both parts")
        source = classical.strip()
        if not source.endswith("}") or source[1:-1].count(";") != 1:
            raise SourceError("Write a Hoare assertion as '{ classical ; quantum }'")
        classical, quantum = (part.strip() for part in source[1:-1].split(";", 1))
        if not classical or not quantum:
            raise SourceError("Both parts of a Hoare assertion must be present")
    quantum = "I" if quantum is None else quantum
    if not isinstance(classical, str) or not isinstance(quantum, str):
        raise SourceError("Write assertions as source strings; backend objects are not needed")
    return AssertionSpec(classical, quantum)


def _assertion_spec(value):
    if isinstance(value, AssertionSpec):
        return value
    if isinstance(value, str) and value.strip().startswith("{"):
        return assertion(value)
    raise SourceError("Use '{ classical ; quantum }' or assertion(classical, quantum)")


@dataclass(frozen=True)
class HoareTriple:
    pre: AssertionSpec
    protocol: Protocol
    post: AssertionSpec

    def __str__(self):
        triple = f"{self.pre}\n{self.protocol.name}\n{self.post}"
        declarations = []
        for p in self.protocol._parsed.states:
            size = "one" if p.qubits == 1 else "two"
            declarations.append(f"For every normalized {size}-qubit state {p.name}:")
        for p in self.protocol._parsed.parameters:
            declarations.append(f"For every phase {p.name} with 0 <= {p.name} < 2*pi:")
        if declarations:
            triple = "\n".join(declarations) + "\n" + triple
        return triple


class HoareReport(Report):
    """A source triple with a concise result; full obligations remain inspectable."""
    def __init__(self, triple, report):
        super().__init__(report.program, report.mode, report.obligations, derivation=report.derivation,
                         backend=report.backend, specification=report.specification)
        self.triple = triple

    def __str__(self):
        result = f"{self.triple}\n\n{self.status} ({self.mode})"
        for condition in self.obligations:
            if condition.status != "PASSED":
                result += "\n" + str(condition)
        if self.derivation is not None:
            result += "\n\n" + self.derivation.summary()
        return result

    __repr__ = __str__

    def details(self):
        return Report.__str__(self)

    def explain(self, *, matrices=False):
        if self.derivation is None:
            raise SourceError("This report does not contain a derivation trace")
        return ProofView(self.derivation, matrices=matrices)

    def _repr_html_(self):
        result = f"<pre>{escape(str(self))}</pre>"
        if self.derivation is not None:
            result += "<details><summary>Expand the calculation and intermediate predicates</summary>"
            result += self.derivation.html(expanded=False, include_summary=False) + "</details>"
        return result


def _quantum_effect(source, backend, symbols):
    try:
        tree = ast.parse(dedent(source).strip().replace("^", "**"), mode="eval").body
    except SyntaxError as error:
        raise SourceError(f"Invalid quantum predicate: {error.msg}") from None
    dimension = 2 ** len(backend.registers)
    identity = sp.ImmutableMatrix(sp.eye(dimension))

    def build(node):
        # Return (kind, classical dependencies, quantum support, evaluator).
        if isinstance(node, ast.Name) and node.id == "I":
            return "effect", set(), set(), lambda state: identity
        if isinstance(node, ast.Constant) and type(node.value) is int and node.value in (0, 1):
            matrix = identity * node.value
            return "effect", set(), set(), lambda state: matrix
        if isinstance(node, ast.Subscript) and isinstance(node.value, (ast.Name, ast.Call)):
            arguments = ()
            if isinstance(node.value, ast.Call):
                call = node.value
                if not isinstance(call.func, ast.Name) or call.keywords:
                    raise SourceError("Use a declared gate or state name with positional parameters")
                name = call.func.id
                arguments = tuple(call.args)
            else:
                name = node.value.id
            values = node.slice.elts if isinstance(node.slice, ast.Tuple) else [node.slice]
            if not all(isinstance(q, ast.Name) and q.id in backend.registers for q in values):
                raise SourceError("Quantum predicates must name declared qubits")
            targets = tuple(q.id for q in values)
            if len(set(targets)) != len(targets):
                raise SourceError("Quantum predicate registers must be distinct")
            dependencies = set()
            matrix_at = None
            if name in {"R", "Equator"}:
                parameters = {p.name for p in backend.parameters}
                if (len(arguments) != 1 or not isinstance(arguments[0], ast.Name)
                        or arguments[0].id not in parameters or len(targets) != 1):
                    raise SourceError(f"{name} requires one declared phase parameter and one qubit")
                phase = phase_symbol(arguments[0].id)
                matrix = sp.ImmutableMatrix(sp.diag(1, phase)) if name == "R" else projector(sp.Matrix([1, phase]) / sp.sqrt(2))
                kind = "unitary" if name == "R" else "effect"
            elif name == "rho":
                parameters = {p.name: p for p in backend.state_parameters}
                if (len(arguments) != 1 or not isinstance(arguments[0], ast.Name)
                        or arguments[0].id not in parameters):
                    raise SourceError("rho requires a declared normalized state parameter")
                parameter = parameters[arguments[0].id]
                if len(targets) != parameter.qubits:
                    raise SourceError(f"rho({parameter.name}) requires {parameter.qubits} distinct qubits")
                matrix, kind = state_projector(parameter.name, parameter.qubits), "effect"
            elif name in {family.name for family in backend.gate_families}:
                if len(arguments) != 1 or len(targets) != 1:
                    raise SourceError("A gate family requires one classical selector and one qubit")
                selector = _formula(ast.unparse(arguments[0]), symbols)
                if not z3.is_int(selector):
                    raise SourceError("Gate family selectors must be integer expressions")
                dependencies = {str(v) for v in get_vars(selector)}
                command = ir.Gate(name, targets, (selector,))
                matrix_at = lambda state: gate_matrix(command, state, backend)
                kind = "unitary"
            elif name in GATES:
                if arguments:
                    raise SourceError("This primitive gate does not take parameters")
                arity = 2 if name == "CNOT" else 1
                if len(targets) != arity:
                    raise SourceError(f"{name} requires {arity} qubits")
                matrix, kind = GATES[name], "unitary"
            elif name == "Bell" and len(targets) == 2 and not arguments:
                matrix, kind = projector(BELL), "effect"
            elif name == "Zero" and len(targets) == 1 and not arguments:
                matrix, kind = sp.ImmutableMatrix([[1, 0], [0, 0]]), "effect"
            elif name == "Plus" and len(targets) == 1 and not arguments:
                matrix, kind = sp.ImmutableMatrix([[1, 1], [1, 1]]) / 2, "effect"
            else:
                raise SourceError(f"Unknown quantum predicate or wrong arity: {name}")
            indices = tuple(backend.registers.index(q) for q in targets)
            if matrix_at is not None:
                return kind, dependencies, set(targets), lambda state: embed(matrix_at(state), indices, len(backend.registers))
            embedded = embed(matrix, indices, len(backend.registers))
            return kind, dependencies, set(targets), lambda state: embedded
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            kind, dependencies, support, value = build(node.left)
            if kind != "unitary":
                raise SourceError("Only unitary gates can have a classical exponent")
            exponent = _formula(ast.unparse(node.right), symbols)
            if not z3.is_int(exponent):
                raise SourceError("Gate exponents must be integer expressions")
            dependencies |= {str(v) for v in get_vars(exponent)}

            def powered(state):
                power = evaluate(exponent, state, backend)
                if abs(power) > 64:
                    raise SourceError("Exact gate exponents are limited to absolute value 64")
                return clean(value(state) ** power)

            return kind, dependencies, support, powered
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mult):
            lk, ld, ls, left = build(node.left)
            rk, rd, rs, right = build(node.right)
            if lk == "effect" and rk == "unitary":
                raise SourceError("Write gate application before its predicate: U[q] * A")
            if lk == rk == "effect" and ls & rs:
                raise SourceError("Use * between predicates on disjoint registers")
            kind = "unitary" if lk == rk == "unitary" else "effect"

            def multiplied(state):
                a, b = left(state), right(state)
                return clean(a * b * a.H) if lk == "unitary" and rk == "effect" else clean(a * b)

            return kind, ld | rd, ls | rs, multiplied
        raise SourceError("Use I, Bell[a,b], Zero[q], Plus[q], rho(psi)[q], Equator(alpha)[q], tensor products, and declared unitary applications")

    kind, dependencies, _, value = build(tree)
    if kind != "effect":
        raise SourceError("A quantum assertion needs a predicate after its gates")
    cases = []
    for state in states(backend, True, dependencies, limit=1024):
        condition = z3.And(*[symbols[name] == ir.expr(state[name]) for name in sorted(dependencies)])
        cases.append((condition, clean(value(state))))
    return Effect(dedent(source).strip(), tuple(cases))


def verify(precondition=None, protocol=None, postcondition=None, *, pre=None, post=None,
           invariant=None, decreases=None, definitions=None, **limits):
    """Verify {pre} program {post}, in that order.

    Preferred: verify("{ phi ; A }", program, "{ psi ; B }", ...).
    The earlier verify(program, pre=..., post=...) spelling remains supported.
    """
    if precondition is None and isinstance(protocol, Protocol) and postcondition is None:
        pass  # Earlier fully keyword-based spelling: protocol=..., pre=..., post=...
    elif isinstance(precondition, Protocol):
        if protocol is not None or postcondition is not None:
            raise SourceError("Use verify(precondition, program, postcondition)")
        protocol = precondition
    else:
        if pre is not None or post is not None:
            raise SourceError("Do not mix positional Hoare assertions with pre/post keywords")
        pre, post = precondition, postcondition
    if not isinstance(protocol, Protocol):
        raise SourceError("The middle argument must be a program definition")
    pre, post = _assertion_spec(pre), _assertion_spec(post)
    triple = HoareTriple(pre, protocol, post)
    if protocol._parsed.arrays or protocol._parsed.has_naturals:
        if limits:
            raise SourceError("The unbounded proof rule does not use finite exploration limits")
        from .indexed_program import verify_indexed
        report = verify_indexed(triple, invariant, decreases, definitions)
        report.specification["source"] = _specification_source(triple, invariant, decreases)
        return report
    if definitions is not None:
        raise SourceError("IndexedDefinitions apply only to indexed/natural-variable programs")
    backend = protocol._lower()
    initial, final = pre._compile(backend), post._compile(backend)
    if invariant is None:
        if any(p.branches for p in backend.processes):
            raise SourceError("A guarded protocol requires an explicit invariant")
        if decreases is not None:
            raise SourceError("A loop-free program does not need a ranking function")
        from .verifier import check_hoare
        report = Report(backend.name, "loop-free correctness", [check_hoare(backend, initial, backend.initialization, final, **limits)],
                        backend=backend, specification={"pre": initial, "invariant": None, "post": final, "variant": None,
                                                        "source": _specification_source(triple, None, None)})
        report.derivation = ProofPlan("Local WP / Conseq", "semantic predicate transformers", report)
        return HoareReport(triple, report)
    invariant = _assertion_spec(invariant)
    symbols = {v.name: v.symbol for v in backend.variables}
    rank = None if decreases is None else _formula(decreases, symbols)
    report = verify_distributed(backend, initial, invariant._compile(backend), final, variant=rank, **limits)
    report.specification["source"] = _specification_source(triple, invariant, decreases)
    return HoareReport(triple, report)


def _specification_source(triple, invariant, decreases):
    """The specification exactly as written, for the certificate."""
    invariant = None if invariant is None else _assertion_spec(invariant)
    return {"pre": str(triple.pre), "post": str(triple.post),
            "invariant": None if invariant is None else str(invariant),
            "decreases": decreases, "triple": str(triple)}
