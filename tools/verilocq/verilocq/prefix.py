"""Exact finite-prefix verification from executable fresh-array programs.

This source frontend supports at most two processes and observes first acceptance
before a symbolic horizon n. It checks
all scheduler alternatives of an actual attempt and closes the finite set of
restart configurations under counter translation before applying indexed
induction. It makes no infinite-dimensional total-correctness assertion.
"""
from dataclasses import dataclass, field
from collections import deque
from copy import deepcopy
from pathlib import Path
import json

import sympy as sp
import z3

from .syntax import Assign, Gate, If, Measure, Reset, Skip, Send, Receive, Unsupported, expr, names, live_before
from .quantum import clean, embed, evaluate, gate_matrix, psd
from .indexed_program import IndexedDefinitions
from . import indexed as ix
from .frontend import _formula, SourceError


@dataclass(frozen=True)
class Configuration:
    values: tuple
    pending: tuple


@dataclass
class PrefixReport:
    program: str
    family: str
    status: str
    detail: str
    evidence: dict
    _proof: object = field(default=None,repr=False,compare=False)

    def save_rocq_proof(self, path, repository=None):
        """Compile the source-replayed finite-controller first-hit theorem."""
        from .rocq import check_rocq_goals
        if self._proof is None:
            raise Unsupported("An incomplete prefix result has no proof to export")
        attempt, definition, starts = self._proof
        attempt.replay()
        source = _rocq_prefix(self.program,attempt,definition,starts)
        import tempfile
        with tempfile.TemporaryDirectory(prefix="verilocq_prefix_") as temp:
            candidate=Path(temp)/Path(path).name
            candidate.write_text(source)
            checked=check_rocq_goals(candidate,repository or Path.home()/"LocQHL")
            if checked["open_goals"] or checked["pending_conditions"]:
                raise Unsupported("The finite-prefix theorem still has open conditions")
            Path(path).write_text(source)
        return {**checked,"status":"PREFIX_PROOF_CHECKED","proof_complete":True,
                "mode":self.mode,"proof_scope":"extracted finite restart controller first-hit mass",
                "source_process_limit":2,
                "trusted_connection":"Python source DAG/schedule/counter replay and IndexedFamily finite-sum-to-recurrence induction",
                "source_replayed":True,"path":str(Path(path).resolve())}

    @property
    def verified(self):
        return self.status == "VERIFIED"

    @property
    def mode(self):
        return "finite-prefix first-acceptance, for every n >= 0"

    def __str__(self):
        return f"{self.program}: {self.status} ({self.mode})\n{self.detail}"

    def certificate(self):
        return {"format": "verilocq-prefix/1", "program": self.program,
                "family": self.family, "status": self.status, "mode": self.mode,
                "source_process_limit": 2,
                "trust": "Python source/instrument replay, exact SymPy arithmetic, Z3 and indexed induction kernel",
                "rocq_proof_scope": "extracted finite restart controller first-hit mass; source lowering and input-family finite-sum connection are replayed in Python",
                "evidence": self.evidence}


class _Attempt:
    def __init__(self, schema, definitions, accepted, target, budget):
        self.schema, self.definitions = schema, definitions
        self.variables = tuple(schema.variables)
        self.counters = tuple(dict.fromkeys(definitions.counters.values()))
        self.symbols = {v.name: v.symbol for v in self.variables}
        self.accepted = _formula(accepted, self.symbols)
        schema.validate_expr(self.accepted, boolean=True)
        if names(self.accepted) & (set(self.counters) | set(schema.proof_parameters)):
            raise Unsupported("The accepting observation may not depend on absolute counters or proof parameters")
        self.target = clean(target)
        self.n = len(schema.registers)
        self.dimension = 2 ** self.n
        if (self.target.shape != (self.dimension,self.dimension)
                or psd(self.target) is not True
                or psd(clean(sp.eye(self.dimension)-self.target)) is not True):
            raise Unsupported("The accepted-output target is not a checked local effect")
        self.zero = sp.ImmutableMatrix(sp.zeros(self.dimension))
        self.identity = sp.ImmutableMatrix(sp.eye(self.dimension))
        self.budget = budget
        self.memo, self.visiting, self.boundaries, self.nodes = {}, set(), set(), []
        self.position = {v.name:i for i,v in enumerate(self.variables)}
        self.frontier_checked=set();self.frontier_nodes=0
        self.owner_counters=tuple(tuple(c for c in self.counters if self.schema.varmap[c].owner==process.name) for process in self.schema.processes)
        self._check_homogeneity()

    def _check_homogeneity(self):
        from .syntax import access
        if len(self.schema.processes)>2:
            raise Unsupported("Source-connected finite-prefix verification currently supports at most two processes")
        executable = set(self.symbols)-set(self.schema.proof_parameters)
        naturals = {v.name for v in self.variables if v.domain is None} - set(self.schema.proof_parameters)
        if naturals != set(self.counters):
            raise Unsupported("Finite-prefix restart checking requires exactly the declared current counters as executable naturals")
        protected=set(self.counters)|set(self.schema.proof_parameters)
        def protected_writes(commands):
            for command in commands:
                if isinstance(command,Assign) and command.target in self.schema.proof_parameters:
                    raise Unsupported("Proof parameters may not be assigned")
                if isinstance(command,Measure) and command.target in protected:
                    raise Unsupported("Measurement may not overwrite a current counter or proof parameter")
                if isinstance(command,If):
                    protected_writes(command.then);protected_writes(command.otherwise)
        for process in self.schema.processes:
            protected_writes(process.init)
            for branch in process.branches:
                if isinstance(branch.action,Receive) and branch.action.target in protected:
                    raise Unsupported("Communication may not overwrite a current counter or proof parameter")
                protected_writes(branch.body)
            needed = {c for c in self.counters if self.schema.varmap[c].owner == process.name}
            needed |= {v for v in names(self.accepted) if self.schema.varmap[v].owner == process.name}
            for branch in process.branches:
                needed |= names(branch.guard)
                if isinstance(branch.action, Send):
                    needed |= names(branch.action.value)
                incoming = live_before(branch.body,set())
                if isinstance(branch.action,Receive):incoming.discard(branch.action.target)
                needed |= incoming
            # No arbitrary scratch initialization may be silently chosen.
            if live_before(process.init, needed) & executable:
                raise Unsupported("Finite-prefix verification needs initialization to establish every read classical input")
            def block(commands, initializing):
                for command in commands:
                    if isinstance(command, Assign):
                        if command.target in self.counters:
                            expected = expr(0) if initializing else self.symbols[command.target]+1
                            if not z3.is_true(z3.simplify(expr(command.value)==expected)):
                                raise Unsupported("Current counters must initialize at zero and advance by exactly one")
                        elif names(command.value) & set(self.counters):
                            raise Unsupported("Classical data may not depend on the absolute current counter")
                    elif isinstance(command, If):
                        if names(command.condition) & set(self.counters):
                            raise Unsupported("Control may not depend on the absolute current counter")
                        block(command.then,initializing); block(command.otherwise,initializing)
                    elif isinstance(command, Gate):
                        for parameter in command.parameters:
                            if isinstance(parameter,z3.ExprRef) and names(parameter) & set(self.counters):
                                raise Unsupported("Gate data may not depend on the absolute current counter")
            def initialized(commands, assigned):
                assigned=set(assigned)
                for command in commands:
                    if isinstance(command, If):
                        assigned = initialized(command.then,assigned) & initialized(command.otherwise,assigned)
                    elif isinstance(command, (Gate,Measure,Reset)):
                        targets=command.targets if isinstance(command,Gate) else (command.qubit,)
                        if any(self.definitions.counters[q] not in assigned for q in targets):
                            raise Unsupported("A current counter is read by a quantum access before initialization")
                        if isinstance(command,Measure):assigned.add(command.target)
                    elif isinstance(command,Assign):assigned.add(command.target)
                return assigned
            initialized(process.init,set())
            block(process.init,True)
            for branch in process.branches:
                if names(branch.guard) & set(self.counters):
                    raise Unsupported("Communication guards may not depend on the absolute current counter")
                if isinstance(branch.action,Send) and names(branch.action.value) & set(self.counters):
                    raise Unsupported("Messages may not depend on the absolute current counter")
                block(branch.body,False)

    def state(self, configuration):
        return {v.name:value for v,value in zip(self.variables,configuration.values)}

    def config(self, state, pending):
        return Configuration(tuple(state[v.name] for v in self.variables),tuple(tuple(p) for p in pending))

    def key(self, configuration):
        return (tuple((type(x).__name__,x) for x in configuration.values),
                tuple(tuple(id(c) for c in block) for block in configuration.pending))

    def set(self, state, target, value):
        variable=self.schema.varmap[target]
        if variable.domain is not None:
            if type(value) is not type(variable.domain[0]) or value not in variable.domain:
                raise Unsupported("An attempt escapes a declared classical domain")
        elif type(value) is not int or value < 0:
            raise Unsupported("An attempt produces a non-natural counter")
        return dict(state, **{target:value})

    def _local(self, configuration, i):
        state=self.state(configuration)
        command,*rest=configuration.pending[i]
        pending=list(configuration.pending); pending[i]=tuple(rest)
        def finish(next_state, kraus=None):
            return self.config(next_state,pending), self.identity if kraus is None else kraus
        if isinstance(command, Skip):return (finish(state),)
        if isinstance(command, Assign):
            return (finish(self.set(state,command.target,evaluate(command.value,state,self.schema))),)
        if isinstance(command, If):
            chosen=command.then if evaluate(command.condition,state,self.schema) else command.otherwise
            pending[i]=tuple(chosen)+tuple(rest)
            return ((self.config(state,pending),self.identity),)
        targets=command.targets if isinstance(command,Gate) else (command.qubit,)
        indices={state[self.definitions.counters[q]] for q in targets}
        if len(indices)!=1:raise Unsupported("A local operation crosses attempt indices")
        at=next(iter(indices))
        if at==1:return None  # wait at the next fresh attempt, without executing it
        if at!=0:raise Unsupported("An attempt accesses an index outside its current fresh cell")
        if isinstance(command,Gate):
            matrix=embed(gate_matrix(command,state,self.schema),tuple(self.schema.registers.index(q) for q in targets),self.n)
            return (finish(state,matrix),)
        if isinstance(command,(Measure,Reset)):
            branches=[]
            for outcome in (0,1):
                local=sp.zeros(2);local[outcome if isinstance(command,Measure) else 0,outcome]=1
                matrix=embed(sp.ImmutableMatrix(local),(self.schema.registers.index(command.qubit),),self.n)
                output=self.set(state,command.target,outcome) if isinstance(command,Measure) else state
                branches.append(finish(output,matrix))
            return tuple(branches)
        raise Unsupported("Unsupported local command in finite-prefix semantics")

    def _communications(self, configuration):
        state=self.state(configuration);result=[]
        for i,left in enumerate(self.schema.processes):
            if configuration.pending[i]:continue
            for j in range(i+1,len(self.schema.processes)):
                if configuration.pending[j]:continue
                right=self.schema.processes[j]
                for a,bra in enumerate(left.branches):
                    for b,brb in enumerate(right.branches):
                        if not (evaluate(bra.guard,state,self.schema) and evaluate(brb.guard,state,self.schema)):continue
                        if bra.action.channel!=brb.action.channel or type(bra.action) is type(brb.action):continue
                        send,recv=(bra.action,brb.action) if isinstance(bra.action,Send) else (brb.action,bra.action)
                        after=self.set(state,recv.target,evaluate(send.value,state,self.schema))
                        pending=list(configuration.pending);pending[i]=bra.body;pending[j]=brb.body
                        result.append(("communication",(i,a,j,b),((self.config(after,pending),self.identity),)))
        return tuple(result)

    def _check_deferred_frontier(self, configuration):
        """Check that omitted next-cell actions cannot affect the old attempt.

        Explore their classical outcomes without assuming a quantum input.
        Future information may move among advanced processes, but cannot reach
        a process still in the preceding attempt. The finite acyclic preview
        also excludes starvation by a next-round subsystem before the barrier.
        """
        state=self.state(configuration)
        def quantum_index(command,state):
            targets=command.targets if isinstance(command,Gate) else (command.qubit,)
            return {state[self.definitions.counters[q]] for q in targets}
        fresh=any(block and isinstance(block[0],(Gate,Measure,Reset))
                  and quantum_index(block[0],state)=={1} for block in configuration.pending)
        if not fresh:return
        root=self.key(configuration)
        if root in self.frontier_checked:return
        # A global scheduler can inspect an early future measurement before
        # resolving an old nondeterministic handshake. Conflicting choices
        # cannot be commuted across that observation, even without a message.
        participants=[]
        for _,actor,_ in self._communications(configuration):
            i,_,j,_=actor;actors={i,j}
            if any(actors & previous for previous in participants):
                raise Unsupported("Deferred next-cell actions may not precede conflicting old communication choices")
            participants.append(actors)
        checked=set();visiting=set()
        def advanced(i,state):return bool(self.owner_counters[i]) and all(state[c]==1 for c in self.owner_counters[i])
        def visit(current,future,depth):
            state=self.state(current);counters=tuple(state[c] for c in self.counters)
            if all(c==1 for c in counters):return
            if any(c not in (0,1) for c in counters):
                raise Unsupported("A next-cell fragment runs ahead before all counters synchronize")
            key=(self.key(current),future)
            if key in visiting:raise Unsupported("A next-cell fragment can cycle before the current attempt synchronizes")
            if key in checked:return
            if depth>512 or len(checked)+len(visiting)>=self.budget:
                raise Unsupported("Deferred next-cell scheduling preview budget exceeded")
            if not any(current.pending) and evaluate(self.accepted,state,self.schema):
                raise Unsupported("Next-cell information permits acceptance with unsynchronized counters")
            visiting.add(key)
            for i,block in enumerate(current.pending):
                if not block:continue
                command,*rest=block
                index=quantum_index(command,state) if isinstance(command,(Gate,Measure,Reset)) else None
                if not (advanced(i,state) or i in future or index=={1}):continue
                pending=list(current.pending);pending[i]=tuple(rest)
                if isinstance(command,Skip):
                    successors=((state,future),)
                elif isinstance(command,Assign):
                    successors=((self.set(state,command.target,evaluate(command.value,state,self.schema)),future),)
                elif isinstance(command,If):
                    chosen=command.then if evaluate(command.condition,state,self.schema) else command.otherwise
                    pending[i]=tuple(chosen)+tuple(rest);successors=((state,future),)
                elif index=={1}:
                    marked=future|frozenset((i,))
                    successors=tuple((self.set(state,command.target,outcome),marked) for outcome in (0,1)) if isinstance(command,Measure) else ((state,marked),)
                elif index=={0}:
                    if i in future:raise Unsupported("A next-cell action can feed back into a preceding quantum cell")
                    continue
                else:raise Unsupported("A next-cell fragment crosses attempt indices")
                for after,marked in successors:visit(self.config(after,pending),marked,depth+1)
            for _,actor,branches in self._communications(current):
                i,_,j,_=actor
                if i not in future and j not in future:continue
                if not (advanced(i,state) and advanced(j,state)):
                    raise Unsupported("A next-cell quantum action can communicate with the preceding attempt")
                for child,_ in branches:visit(child,future|frozenset((i,j)),depth+1)
            visiting.remove(key);checked.add(key)
        visit(configuration,frozenset(),0)
        self.frontier_checked.add(root);self.frontier_nodes+=len(checked)

    def choices(self, configuration):
        state=self.state(configuration)
        counters=tuple(state[c] for c in self.counters)
        # The observation stops before any quantum action on the next cell.
        if all(c==1 for c in counters):
            normalized=dict(state)
            for c in self.counters:normalized[c]=0
            restart=self.config(normalized,configuration.pending)
            self.boundaries.add(restart)
            return "restart", restart
        if any(c not in (0,1) for c in counters):
            raise Unsupported("Counters do not describe one attempt")
        self._check_deferred_frontier(configuration)
        active=[i for i,p in enumerate(configuration.pending) if p]
        if not active and evaluate(self.accepted,state,self.schema):
            if any(c != 0 for c in counters):
                raise Unsupported("Acceptance must retain cells from one synchronized current attempt")
            if not evaluate(self.schema.termination,state,self.schema):
                raise Unsupported("The accepting observation must describe protocol termination")
            return "accept", None
        result=[]
        for i in active:
            branch=self._local(configuration,i)
            if branch is not None:result.append(("local",i,branch))
        result.extend(self._communications(configuration))
        if not result:
            raise Unsupported("An attempt blocks or terminates without the specified accepting observation")
        return "steps", tuple(result)

    def run(self, configuration):
        key=self.key(configuration)
        if key in self.memo:return self.memo[key]
        if len(self.memo)+len(self.visiting)>=self.budget:raise Unsupported("Finite-prefix source exploration budget exceeded")
        if key in self.visiting:raise Unsupported("An attempt has a cycle before acceptance or fresh-cell advance")
        self.visiting.add(key)
        kind,data=self.choices(configuration)
        if kind=="accept":answer=(self.target,self.zero)
        elif kind=="restart":answer=(self.zero,self.identity)
        else:
            alternatives=[]
            for label,actor,branches in data:
                head,rejection=self.zero,self.zero
                for child,kraus in branches:
                    a,r=self.run(child)
                    head=clean(head+kraus.H*a*kraus)
                    rejection=clean(rejection+kraus.H*r*kraus)
                alternatives.append((head,rejection))
            answer=alternatives[0]
            if any(clean(a-answer[0])!=self.zero or clean(r-answer[1])!=self.zero for a,r in alternatives[1:]):
                raise Unsupported("The actual scheduler alternatives have different first-hit effects")
        self.visiting.remove(key);self.memo[key]=answer
        self.nodes.append({"configuration":configuration,"kind":kind,"choices":data,"effects":answer})
        return answer

    def replay(self):
        self._check_homogeneity()
        self.frontier_checked.clear();self.frontier_nodes=0
        checked={}
        for node in self.nodes:
            configuration=node["configuration"]
            kind,data=self.choices(configuration)
            if kind!=node["kind"]:raise Unsupported("Source proof changes a terminal observation")
            if kind=="accept":answer=(self.target,self.zero)
            elif kind=="restart":answer=(self.zero,self.identity)
            else:
                if len(data)!=len(node["choices"]):raise Unsupported("Source proof omits a scheduler alternative")
                alternatives=[]
                for choice,recorded in zip(data,node["choices"]):
                    label,actor,branches=choice
                    if label!=recorded[0] or actor!=recorded[1] or len(branches)!=len(recorded[2]):
                        raise Unsupported("Source proof changes the executed command")
                    a,r=self.zero,self.zero
                    for (child,kraus),(old,old_kraus) in zip(branches,recorded[2]):
                        if self.key(child)!=self.key(old) or kraus!=old_kraus:
                            raise Unsupported("Source proof changes a branch or Kraus map")
                        aa,rr=checked[self.key(child)]
                        a=clean(a+kraus.H*aa*kraus);r=clean(r+kraus.H*rr*kraus)
                    alternatives.append((a,r))
                answer=alternatives[0]
                if any(a!=answer for a in alternatives[1:]):raise Unsupported("Source proof does not cover every schedule")
            if answer!=node["effects"]:raise Unsupported("Source proof records an incorrect operator calculation")
            checked[self.key(configuration)]=answer
        return True


def verify_prefix(protocol, *, definitions, family, accepted, target="I", max_states=16384):
    """Verify a first-hit family against every reachable source restart state.

    This source frontend supports at most two processes. Counters must be used
    only as current fresh-cell indices and advanced by
    one. All classical inputs read by the attempt must be established by its
    initialization. Unsupported cases return INCOMPLETE, never VERIFIED.
    """
    if not isinstance(definitions,IndexedDefinitions):raise SourceError("Supply explicit IndexedDefinitions")
    definitions=deepcopy(definitions)
    definitions.validate();schema=protocol._lower(indexed=definitions);schema.validate()
    matches=[f for f in definitions.families if f.name==family]
    if len(matches)!=1:raise SourceError("Choose one explicitly defined indexed family")
    definition=matches[0]
    if target=="I":matrix=sp.eye(2**len(schema.registers))
    elif target in definitions.matrices:matrix=definitions.matrices[target]
    else:raise SourceError("The output target must be I or an explicitly defined local matrix")
    evidence={"scope":"first acceptance among the first n attempts for every n >= 0; arbitrary correlated quantum input",
              "source_process_limit":2,"source_processes":len(schema.processes),
              "infinite_array_total_correctness":False}
    try:
        attempt=_Attempt(schema,definitions,accepted,matrix,max_states)
        state={v.name:(v.domain[0] if v.domain is not None else definitions.parameters.get(v.name,0)) for v in schema.variables}
        initial=attempt.config(state,[p.init for p in schema.processes])
        work=deque([initial]);seen=set();starts=[];expected=None
        while work:
            current=work.popleft();key=attempt.key(current)
            if key in seen:continue
            if len(seen)>256:raise Unsupported("Finite-prefix restart closure budget exceeded")
            seen.add(key);starts.append(current)
            head,rejection=attempt.run(current)
            if expected is None:expected=(head,rejection)
            elif (head,rejection)!=expected:raise Unsupported("The next attempt has different effects in a reachable restart state")
            work.extend(sorted(attempt.boundaries,key=lambda c:repr(attempt.key(c))))
        attempt.replay()
        step=ix.recurrence(definition)
        if step.right.kind!="add":raise Unsupported("Expected a checked first-hit recurrence")
        first,rest=step.right.args
        a=first.args[0];r=rest.args[0]
        if a.kind!="local" or r.kind!="local":raise Unsupported("The first-hit heads must be explicit local effects")
        if clean(definitions.matrices[a.args[0]]-expected[0])!=attempt.zero:
            raise Unsupported("The family head differs from the actual source accepted-output pullback")
        if clean(definitions.matrices[r.args[0]]-expected[1])!=attempt.zero:
            raise Unsupported("The family rejection differs from the actual source retry pullback")
        kernel=ix.Kernel(definitions.matrices)
        induction=ix.effect_induction(definition,kernel);kernel.induction(induction)
        evidence.update({"source_replayed":True,"counter_translation_checked":True,
                         "deferred_next_cell_checked":True,"frontier_configurations":len(attempt.frontier_checked),
                         "frontier_preview_states":attempt.frontier_nodes,
                         "restart_configurations":len(seen),"source_nodes":len(attempt.nodes),
                         "scheduler_alternatives":sum(len(n["choices"]) for n in attempt.nodes if n["kind"]=="steps"),
                         "head":str(expected[0]),"rejection":str(expected[1]),
                         "induction_rules":sorted({s[0] for s in kernel.steps}),
                         "family_recurrence":str(step.right),
                         "connection":"Source attempts and every translated restart have the same accepted and rejected effects. Framing each fresh cell and induction gives the supplied first-hit family for every n."})
        return PrefixReport(schema.name,family,"VERIFIED","Actual source instrument, all scheduling alternatives, translated restart closure and indexed first-hit induction checked",evidence,(attempt,definition,starts))
    except Unsupported as error:
        return PrefixReport(schema.name,family,"INCOMPLETE",str(error),evidence)


def _rocq_prefix(name, attempt, family, starts):
    """Translate replayed source paths and the finite restart controller."""
    from .rocq import _ident, _Scalar, _list
    import sympy as sp
    scalar=_Scalar({})
    matrices=[];cache={}
    def matrix(raw):
        raw=clean(raw)
        if raw in cache:return cache[raw]
        label="prefix_matrix_"+str(len(matrices));cache[raw]=label
        entries=[f" | {r}%nat,{c}%nat => {scalar.entry(sp.srepr(raw[r,c]))}"
                 for r in range(raw.rows) for c in range(raw.cols) if raw[r,c]!=0]
        matrices.append(f"Definition {label} : Square {raw.rows} := fun r c => match r,c with\n"+
                        "\n".join(entries)+"\n | _,_ => C0 end.")
        return label
    node_map={attempt.key(n["configuration"]):n for n in attempt.nodes}
    positions={attempt.key(c):i for i,c in enumerate(starts)}
    def paths(configuration, kraus, depth=0):
        if depth>512:raise Unsupported("Prefix Kraus export depth exceeded")
        node=node_map[attempt.key(configuration)]
        if node["kind"]=="accept":return [(matrix(kraus),None)]
        if node["kind"]=="restart":
            return [(matrix(kraus),positions[attempt.key(node["choices"])])]
        result=[]
        # Replay already checked every scheduler alternative has the same
        # effects; this representative supplies one concrete Kraus instrument.
        for child,step in node["choices"][0][2]:
            result.extend(paths(child,clean(step*kraus),depth+1))
        return result
    instruments=[paths(c,attempt.identity) for c in starts]
    step=ix.recurrence(family).right
    head=attempt.definitions.matrices[step.args[0].args[0].args[0]]
    rejection=attempt.definitions.matrices[step.args[1].args[0].args[0]]
    q,a,r=map(matrix,(attempt.target,head,rejection))
    cases=[f" | {i}%nat => "+_list([f"({k}, "+("None" if nxt is None else f"Some {nxt}%nat")+")" for k,nxt in outcomes])
           for i,outcomes in enumerate(instruments)]
    definitions="Definition source_instruments (state : nat) : list (Square "+str(attempt.dimension)+" * option nat) :=\n match state with\n"+"\n".join(cases)+"\n | _ => [] end."
    bound=len(starts)
    enum="[|"*bound+"s"+"]"*bound
    matrix_names=", ".join(cache.values())
    # Rational source instruments are decided by kernel-checked real algebra.
    # Other exact constants can be exported only when these tactics finish.
    header=f"""(* Generated from actual source instrument replay. Scope: finite first-hit prefixes.
   Python checks source lowering, scheduler coverage and counter translation;
   the theorem below independently proves the extracted finite controller's
   mass identity for every n and every (possibly correlated) input matrix. *)
From Stdlib Require Import Lists.List Reals.Reals Lia.
From QuantumLib Require Import Matrix Quantum Complex.
Import ListNotations.
Local Open Scope matrix_scope.
Module VeriLocQPrefix_{_ident(name)}.
"""
    support=(Path(__file__).parent/"proofs/prefix.v.inc").read_text()
    proof=fr"""
Lemma source_kraus_WF : forall s K next, (s < {bound})%nat ->
 In (K,next) (source_instruments s) -> WF_Matrix K.
Proof.
 intros s K next HS Hin. destruct s as {enum}; try lia;
 cbn [source_instruments In] in Hin;
 repeat match goal with H : _ \/ _ |- _ => destruct H end;
 try contradiction; repeat match goal with H : (_,_) = (_,_) |- _ => inversion H; clear H; subst end;
 unfold {matrix_names}; show_wf.
Qed.
Lemma source_restart_closed : forall s K next, (s < {bound})%nat ->
 In (K,Some next) (source_instruments s) -> (next < {bound})%nat.
Proof.
 intros s K next HS Hin. destruct s as {enum}; try lia;
 cbn [source_instruments In] in Hin;
 repeat match goal with H : _ \/ _ |- _ => destruct H end;
 try contradiction; repeat match goal with H : (_,_) = (_,_) |- _ => inversion H; clear H; subst end; lia.
Qed.
Lemma source_accept_effect : forall s, (s < {bound})%nat ->
 vl_controller_accept (source_instruments s) {q} = {a}.
Proof.
 intros s HS. destruct s as {enum}; try lia;
 cbn [source_instruments vl_controller_accept]; unfold {matrix_names}; lma.
Qed.
Lemma source_retry_effect : forall s, (s < {bound})%nat ->
 vl_controller_retry (source_instruments s) = {r}.
Proof.
 intros s HS. destruct s as {enum}; try lia;
 cbn [source_instruments vl_controller_retry]; unfold {matrix_names}; lma.
Qed.
Lemma source_target_WF : WF_Matrix {q}.
Proof. unfold {q}; show_wf. Qed.
Theorem first_hit_mass : forall n (rho : Square ({attempt.dimension}^n)),
 trace (vl_controller_prefix source_instruments {q} n 0 × rho)%M =
 trace (vl_first_hit_effect {a} {r} n × rho)%M.
Proof.
 intros n rho. apply (vl_controller_first_hit_mass source_instruments {q} {a} {r} {bound});
 eauto using source_kraus_WF, source_restart_closed, source_target_WF,
   source_accept_effect, source_retry_effect; lia.
Qed.
End VeriLocQPrefix_{_ident(name)}.
Check @VeriLocQPrefix_{_ident(name)}.first_hit_mass.
Print Assumptions VeriLocQPrefix_{_ident(name)}.first_hit_mass.
"""
    return "\n\n".join([header,support,*matrices,definitions,proof])
