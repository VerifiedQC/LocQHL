"""Candidate flat matrix equalities for replay by the Rocq kernel.

This computes proof-search witnesses only. Every candidate identity is proved
against the exported operators, then rewrites the actual boundary. No Python
matrix computation or dependency projection is accepted as a Rocq premise.
"""
import ast
from itertools import product
from math import prod
import json

import sympy as sp

from .quantum import clean, embed, GATES, phase_symbol, UnitPhase, StateAmplitude
from .syntax import Unsupported
from .rocq import _ident


def _scalar(source, printer):
    # Validate against the existing strict export vocabulary first.
    printer.scalars.entry(source)
    def read(node):
        if isinstance(node, ast.Constant) and type(node.value) in (str, int, bool):
            return node.value
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -read(node.operand)
        if isinstance(node, ast.Name) and node.id in ('I','pi'):
            return sp.I if node.id=='I' else sp.pi
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            functions={'Integer':sp.Integer,'Rational':sp.Rational,'Add':sp.Add,'Mul':sp.Mul,
                       'Pow':sp.Pow,'sin':sp.sin,'cos':sp.cos,'conjugate':sp.conjugate,
                       'Symbol':sp.Symbol,'UnitPhase':lambda name,**flags:UnitPhase(name),
                       'StateAmplitude':lambda name,**flags:StateAmplitude(name)}
            if node.func.id in functions:
                options={k.arg:read(k.value) for k in node.keywords}
                return functions[node.func.id](*(read(x) for x in node.args),**options)
        raise Unsupported('Unsupported exact scalar witness')
    return read(ast.parse(source,mode='eval').body)


def _value(node,state):
    kind=node['kind'];args=node.get('args',[])
    if kind in ('bool','int'):return node['value']
    if kind=='var':return state[node['name']]
    values=[_value(x,state) for x in args]
    functions={'add':lambda:sum(values),'sub':lambda:values[0]-values[1],
               'mul':lambda:prod(values),'neg':lambda:-values[0],
               'ite':lambda:values[1] if values[0] else values[2],
               'and':lambda:all(values),'or':lambda:any(values),'not':lambda:not values[0],
               'eq':lambda:values[0]==values[1],'iff':lambda:values[0]==values[1],
               'implies':lambda:(not values[0]) or values[1],
               'xor':lambda:bool(values[0])!=bool(values[1]),'lt':lambda:values[0]<values[1],
               'gt':lambda:values[0]>values[1],'le':lambda:values[0]<=values[1],
               'ge':lambda:values[0]>=values[1]}
    if kind not in functions:raise Unsupported('Unsupported classical flat-witness expression')
    return functions[kind]()


class FlatWitnesses:
    def __init__(self,automation):
        self.a=automation;self.p=automation.p
        self.dimension=2**self.p.n
        self.values={};self.labels={};self.steps={};self.memo={};self.record_cache={};self.residuals=set()
        self.start=self.a.original_matrix_count
        self.definitions=[]
        self.zero=sp.ImmutableMatrix(sp.zeros(self.dimension))
        for key,label in self.p.matrix_names.items():
            record=json.loads(key[0]);value=self.record(record)
            self.values[label]=value;self.labels[value]=label
        self.zero_label="Zero"
        self.values["Zero"]=self.zero;self.labels[self.zero]="Zero"
        spec=self.p.c['specification']
        self.records={self.a.case+'_pre':spec['precondition'],self.a.case+'_post':spec['postcondition']}
        if spec.get('invariant'):self.records[self.a.case+'_inv']=spec['invariant']

    def record(self,record):
        key=tuple(tuple(row) for row in record['entries'])
        if key not in self.record_cache:
            self.record_cache[key]=sp.ImmutableMatrix([[_scalar(e,self.p) for e in row] for row in record['entries']])
        return self.record_cache[key]

    def store(self,value):
        value=clean(value)
        if value in self.labels:return self.labels[value]
        record={'rows':value.rows,'cols':value.cols,'entries':[[sp.srepr(value[i,j]) for j in range(value.cols)] for i in range(value.rows)],'symbols':[]}
        label=self.p.matrix(record);self.values[label]=value;self.labels[value]=label
        return label

    def step(self,expression,value):
        if expression in self.steps:return self.steps[expression]
        label=self.store(value)
        if expression not in self.steps:self.steps[expression]=label
        return label

    def plus(self,left,right):
        if left==self.zero_label:return right
        if right==self.zero_label:return left
        return self.step(f'({left} .+ {right})',self.values[left]+self.values[right])

    def dual(self,operator,code,label):
        # Each arithmetic certificate has one flat matrix multiplication.
        # The final dual identity reuses those checked steps by rewriting.
        expression=f'dual {code} {label}'
        if expression in self.steps:return self.steps[expression]
        left=self.step(f'({code}† × {label})',operator.H*self.values[label])
        result=self.step(f'({left} × {code})',self.values[left]*operator)
        self.steps[expression]=result
        return result

    def gate(self,command,state):
        name=command['name'];positions=[self.p.registers.index(q) for q in command['targets']]
        if name in GATES:
            local=GATES[name];code={'H':'hadamard','X':'σx','Z':'σz','CNOT':'σx'}[name]
        elif name=='R':
            parameter=command['parameters'][0]
            if parameter.get('kind')!='phase':raise Unsupported('Flat phase replay needs a declared symbolic phase')
            local=sp.ImmutableMatrix(sp.diag(1,phase_symbol(parameter['name'])));code='(phase_shift angle_'+_ident(parameter['name'])+')'
        else:
            selector=int(_value(command['parameters'][0]['ast'],state))
            family=next(f for f in self.p.p['gate_families'] if f['name']==name)
            choice=next((c for c in family['cases'] if c['selector']==selector),None)
            if choice is None:raise Unsupported('Flat witness encountered a missing source gate case')
            local=self.record(self.p.c['matrices'][choice['matrix']])
            code=self.p.local_gate_names[(name,selector)]
        if name=='CNOT':code=f'(pad_ctrl {self.p.n} {positions[0]} {positions[1]} {code})'
        else:code=f'(pad_u {self.p.n} {positions[0]} {code})'
        return embed(local,tuple(positions),self.p.n),code

    def evaluate(self,name,state):
        key=(name,tuple((v['name'],type(state[v['name']]).__name__,state[v['name']]) for v in self.p.variables))
        if key in self.memo:return self.memo[key]
        transform=self.p.derivation.transforms.get(name)
        if transform:
            kind,*parents=transform
            command=self.p.derivation.commands.get(name)
            if kind=='quant':
                classical,label=self.evaluate(parents[0],state)
                result=True,label if classical else self.zero_label
            elif kind=='assign':
                updated=dict(state);updated[command['target']]=_value(command['value']['ast'],state)
                result=self.evaluate(parents[0],updated)
            elif kind=='if':
                result=self.evaluate(parents[0] if _value(command['condition']['ast'],state) else parents[1],state)
            elif kind=='gate':
                classical,label=self.evaluate(parents[0],state)
                operator,code=self.gate(command,state)
                result=classical,self.dual(operator,code,label)
            elif kind=='measure':
                labels=[];position=self.p.registers.index(command['qubit'])
                for outcome in (0,1):
                    updated=dict(state);updated[command['target']]=outcome
                    classical,label=self.evaluate(parents[0],updated)
                    if not classical:label=self.zero_label
                    operator=embed(sp.ImmutableMatrix(sp.diag(1-outcome,outcome)),(position,),self.p.n)
                    labels.append(self.dual(operator,f'(pad_u {self.p.n} {position} ∣{outcome}⟩⟨{outcome}∣)',label))
                result=True,self.plus(*labels)
            else:raise Unsupported('No flat witness strategy for this transformer')
        else:
            record=self.records.get(name)
            if record is None:
                # Pair restrictions preserve the invariant's quantum predicate.
                if name.startswith(self.a.case+'_pair_') and name.endswith('_pre'):
                    record=self.records.get(self.a.case+'_inv')
                if record is None:raise Unsupported('No flat witness base assertion')
            label=self.zero_label
            for case in reversed(record['quantum']['cases']):
                if _value(case['condition']['ast'],state):
                    atom=self.store(self.record(self.p.c['matrices'][case['matrix']]))
                    label=self.plus(atom,label)
            valid=all(type(state[v['name']]) is type(v['domain'][0]) and state[v['name']] in v['domain'] for v in self.p.variables)
            result=valid and bool(_value(record['classical']['ast'],state)),label
        self.memo[key]=result
        return result

    def boundary(self,pre,post):
        # Enumeration supplies candidates, not an assumption in any theorem.
        # Bound the candidate search; unsupported cases retain raw obligations.
        if sp.prod(len(v['domain']) for v in self.p.variables)>4096:
            raise Unsupported('Flat-witness state budget exceeded')
        for values in product(*(v['domain'] for v in self.p.variables)):
            state=dict(zip((v['name'] for v in self.p.variables),values))
            classical,before=self.evaluate(pre,state)
            if not classical:continue
            _,after=self.evaluate(post,state)
            self.residuals.add(self.step(f'({after} .+ - C1 .* {before})',self.values[after]-self.values[before]))
        self.definitions=self.p.matrices[self.start:]
        return self
