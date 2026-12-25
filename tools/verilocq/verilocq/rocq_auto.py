"""Compiler-checked proof synthesis from finite program structure.

No protocol names, stored program fingerprints, solver verdicts or saved
case-study proof texts are used to select or establish a proof.
"""
from pathlib import Path
import re
import json
import shutil
import subprocess
import os
import signal
import tempfile

from .rocq import _Printer, _ident, check_rocq_goals
from .syntax import Unsupported
from .quantum import clean


def _vars(node):
    if isinstance(node, dict):
        return ({node['name']} if node.get('kind') == 'var' else set()) | set().union(*(_vars(v) for v in node.values()))
    if isinstance(node, list):
        return set().union(*(_vars(v) for v in node))
    return set()


def _nest(items, operator, empty):
    if not items:
        return empty
    result = items[-1]
    for item in reversed(items[:-1]):
        result = f'({item} {operator} {result})'
    return result


def _lemma_name(field):
    return 'proved_' + field.removeprefix('pending_')


class _Automation:
    def __init__(self, printer, source):
        self.p, self.source = printer, source
        self.original_matrix_count = len(printer.matrices)
        self.program_ast = printer.p
        self.case = re.search(r'^Record (\w+)_obligations', source, re.M)[1]
        self.module = re.search(r'^Module (\w+)\.', source, re.M)[1]
        self.theorem = re.findall(r'^Theorem (\w+) :', source, re.M)[-1]
        self.record_start = source.index(f'Record {self.case}_obligations : Prop := {{\n')
        self.body_start = source.index('\n', self.record_start) + 1
        self.record_end = source.index('\n}.', self.body_start)
        self.fields = source[self.body_start:self.record_end].split(';\n')
        self.conditions = [re.search(r'\n  (pending_\w+) :\n    (.*)', f).groups() for f in self.fields]
        self.prefix = source[:source.index('(* This record has NOT')]
        self.end = f'\nEnd Parameters.\nEnd {self.module}.\n'
        definitions = re.findall(r'^Definition (\w+)', self.prefix, re.M)
        self.assertions = ' '.join(x for x in definitions if x.startswith(self.case + '_') or x in ('theta', 'C_inv'))
        # Keep matrix definitions opaque during classical simplification.
        self.classical = ' '.join(x for x in definitions if x not in ('dim', 'gates', 'measurements') and not x.startswith(('matrix_', 'local_gate_')))
        self.classical += ''' holds classical_part formula_holds evalb eval_bool eval eval_expr
          i_fn i_rl b_eq r_eq b_lt r_lt e_int e_true e_false b_var
          map flat_map fconj fold_right term_formula p_loop br_cond br_guard g_cond
          assertion_restrict assertion_subst conditional_pre pre_unitary
          formula_subst bexpr_subst expr_subst pair_guard'''

    def domains(self):
        facts = []
        for v in self.p.variables:
            values = [f's v_{_ident(v["name"])} = ' + (f'v_bool {str(x).lower()}' if type(x) is bool else f'v_int ({x})%Z') for x in v['domain']]
            facts.append(_nest(values, r'\/', 'False'))
        proposition = _nest(facts, '/\\', 'True')
        return f'''Lemma auto_domains s : holds Sig s domains -> {proposition}.
Proof.
 cbv [holds domains formula_holds evalb eval_bool eval eval_expr Sig sigma
      i_rl relations b_eq r_eq e_int e_true e_false map].
 rewrite ?andb_true_iff, ?orb_true_iff.
 repeat rewrite andb_true_iff || rewrite orb_true_iff || rewrite vl_value_eq_true.
 tauto.
Qed.
'''

    def domain_setup(self):
        count = len(self.p.variables)
        if count == 1:
            return 'pose proof (auto_domains s HD) as D0.'
        pattern = 'D' + str(count - 1) if count else ''
        for i in reversed(range(count - 1)):
            pattern = f'[D{i} {pattern}]'
        return f'destruct (auto_domains s HD) as {pattern}.' if count else ''

    def enumerate(self, names, conclusion):
        proof = [f'cbv [{self.classical}] in *;']
        for i, v in enumerate(self.p.variables):
            if v['name'] not in names:
                continue
            pattern = f'E{i}'
            for _ in v['domain'][:-1]:
                pattern = f'[E{i}|{pattern}]'
            proof.append(f'destruct D{i} as {pattern}; rewrite ?E{i} in *; cbn in *; rewrite ?andb_false_r in *; try discriminate;')
        # Reduction can expose terms below initially opaque projections.
        eqs = ','.join(f'?E{i}' for i,v in enumerate(self.p.variables) if v['name'] in names)
        if eqs:
            proof.append(f'cbv [{self.classical}] in *; rewrite {eqs} in *; cbn in *; rewrite ?andb_false_r in *;')
        proof.append(conclusion)
        return '\n'.join(proof)

    def enumerate_classical(self, names, conclusion):
        # Quantum certificate hypotheses are intentionally left opaque here.
        steps=[f'cbv [{self.classical}] in H |- *;']
        equations=[]
        for i,variable in enumerate(self.p.variables):
            if variable['name'] not in names:continue
            pattern=f'E{i}'
            for _ in variable['domain'][:-1]:pattern=f'[E{i}|{pattern}]'
            destruct=f'destruct D{i} as {pattern};' if len(variable['domain'])>1 else f'rename D{i} into E{i};'
            steps.append(destruct+f' cbv [v_{_ident(variable["name"])}] in E{i}; rewrite ?E{i} in H |- *; cbn in H |- *; rewrite ?andb_false_r in H |- *; try discriminate;')
            equations.append('?E'+str(i))
        if equations:
            steps.append(f'cbv [{self.classical}] in H |- *; rewrite '+','.join(equations)+' in H |- *; cbn in H |- *; rewrite ?andb_false_r in H |- *;')
        return '\n'.join(steps+[conclusion])

    def enumerate_quantum(self, names):
        # Reduce only the classical premise here. Reducing HX/HY at this
        # point duplicates full symbolic matrix products for every store.
        steps = [f'cbv [{self.classical}] in H;']
        equations=[]
        for i, variable in enumerate(self.p.variables):
            if variable['name'] not in names:
                continue
            pattern=f'E{i}'
            for _ in variable['domain'][:-1]:
                pattern=f'[E{i}|{pattern}]'
            destruct=f'destruct D{i} as {pattern};' if len(variable['domain'])>1 else f'rename D{i} into E{i};'
            steps.append(destruct+f' cbv [v_{_ident(variable["name"])}] in E{i}; rewrite ?E{i} in H; cbn in H; rewrite ?andb_false_r in H; try discriminate;')
            equations.append('?E'+str(i))
        return '\n'.join(steps)+' idtac.', ','.join(equations)

    def invariant_domain(self):
        return f'''assert (HD : holds Sig s domains).
 {{ unfold holds in H; cbn [theta {self.case}_inv classical_part formula_holds] in H.
    apply andb_true_iff in H; exact (proj1 H). }}
 {self.domain_setup()}
 clear HD.
'''

    def program(self):
        assumptions = re.findall(r'^Hypothesis (\w+)', self.prefix, re.M)
        clear = 'clear ' + ' '.join(assumptions) + '.\n' if assumptions else ''
        count = len(self.program_ast['processes'])
        pattern = '[|' * (count + 1) + 'index' + ']' * (count + 1)
        enum = f'''destruct i as {pattern}; destruct j as {pattern.replace('index','other')};
 cbn [{self.case} nth_error] in Hi,Hj; try discriminate; try congruence;
 inversion Hi; inversion Hj; subst; clear Hi Hj'''
        channels = len({b['action']['channel'] for p in self.program_ast['processes'] for b in p['branches']})
        cp = '[|' * (channels + 1) + 'c' + ']' * (channels + 1)
        return clear + f'''split.
 - split; [discriminate | split].
   + intros i j Si Sj Hne Hi Hj. {enum}; split.
     all: vm_compute; intros; firstorder congruence.
   + intros c H. destruct c as {cp}; vm_compute in H |- *; intuition lia.
 - intros i j Si Sj u v Hne Hi Hj Hu Hv. {enum}.
   all: vm_compute in Hu,Hv;
     repeat match goal with
     | H : _ \\/ _ |- _ => destruct H
     | H : exists _, _ |- _ => destruct H
     | H : _ /\\ _ |- _ => destruct H
     end; try contradiction; try discriminate;
     repeat match goal with H : qc_var _ = qc_var _ |- _ => inversion H; clear H; subst end;
     vm_compute; congruence.
'''

    def nonnegative(self):
        names = _vars(self.p.c['specification']['variant']['ast'])
        return 'intros s H.\n' + self.invariant_domain() + self.enumerate(names, 'try discriminate; eexists; split; reflexivity || lia.')

    def no_deadlock(self):
        processes = self.program_ast['processes']
        indexes = {p['name']: i for i,p in enumerate(processes)}
        text = ['intros s H Hnone.', self.invariant_domain()]
        names = set()
        for proc in processes:
            for b in proc['branches']:
                names |= _vars(b['guard']['ast'])
        for k, pair in enumerate(self.program_ast['pairs']):
            a,b = pair['sender'],pair['receiver']
            i,j = indexes[a['process']],indexes[b['process']]
            left, right = a, b
            if i > j:
                i, j, left, right = j, i, b, a
            ai = next(n for n,br in enumerate(processes[i]['branches']) if br['name']==left['branch'])
            bi = next(n for n,br in enumerate(processes[j]['branches']) if br['name']==right['branch'])
            an = f'{self.case}_{_ident(left["process"]).lower()}_{_ident(left["branch"])}'
            bn = f'{self.case}_{_ident(right["process"]).lower()}_{_ident(right["branch"])}'
            x = f'v_{_ident(b["target"])}'
            e = self.p.expression(a['value']['ast'])
            text += [f'assert (MP{k} : matching_pair {self.case} {i}%nat {j}%nat {an} {bn} {x} {e}).',
                     f'{{ eapply mk_matching_pair with (a:={ai}%nat) (b:={bi}%nat); cbn; reflexivity || lia. }}',
                     f'pose proof (Hnone _ _ _ _ _ _ MP{k}) as NP{k}. clear MP{k}.']
        text += ['clear Hnone.',self.enumerate(names, 'try discriminate; intuition congruence.')]
        return '\n'.join(text)

    def interpretation(self):
        gate_count = len({c["name"] for c in self.p.commands() if c["kind"] == "gate"})
        pattern = "[|" * max(1, gate_count) + "u" + "]" * max(1, gate_count)
        local = ", ".join(re.findall(r"^Definition (local_gate_\w+)", self.prefix, re.M))
        arithmetic = ("unfold " + local + "; " if local else "")
        return f"""change (wf_interp (mk_interp dim functions relations position
   (vl_gates dim position gate_definitions) (vl_measurements dim position))).
 apply vl_interpretation_wf.
 - intros [k|a i]; cbn [position]; unfold dim;
     first [apply Nat.mod_upper_bound; lia | lia].
 - intros u vs. destruct u as {pattern}.
   all: cbn [gate_definitions vl_local].
   all: destruct vs as [|v [|w vs]]; try destruct v; cbn;
     repeat match goal with |- WF_Unitary (if ?b then _ else _) => destruct b end;
     first [apply id_unitary | apply H_unitary | apply σx_unitary | apply σz_unitary | apply phase_unitary | idtac].
   all: {arithmetic}split; [show_wf |].
   all: {self.matrix_algebra()}
"""

    def matrix_wellformed(self):
        matrices=re.findall(r'^Definition ((?:matrix_|local_gate_)\w+)',self.prefix,re.M)
        return ' '.join(
            f'try (let M := constr:({matrix}) in first [match goal with H : WF_Matrix M |- _ => idtac end | '
            f'let W := fresh "WF_{matrix}" in assert (W : WF_Matrix M) by (unfold {matrix}; show_wf)]);'
            for matrix in matrices)

    def matrix_algebra(self):
        matrices = re.findall(r"^Definition ((?:matrix_|local_gate_)\w+)", self.prefix, re.M)
        wellformed = self.matrix_wellformed()
        unfold = " ".join(f"try (let M := constr:({matrix}) in unfold {matrix});" for matrix in matrices)
        angles = [value for state in self.p.p["state_parameters"] if state["qubits"] == 1
                  for value in ("theta_"+_ident(state["name"]), "phi_"+_ident(state["name"]))]
        angles += ["angle_"+_ident(name) for name in self.p.phases]
        normalization = " ".join(f"pose proof (sin2_cos2 {angle}) as HT{i};" for i, angle in enumerate(angles))
        normalization += " ".join(f"pose proof (f_equal fst {name}) as HN{i}; cbv [Cplus Cmult Cconj RtoC fst snd] in HN{i};"
                                   for i, name in enumerate(re.findall(r"^Hypothesis (normalized_\w+)", self.prefix, re.M)))
        from sympy import factorint
        radical_names=[]
        for value in sorted(set(map(int,re.findall(r'sqrt \((\d+)\)%R',self.prefix)))):
            if value<2:continue
            factors=[prime for prime,power in sorted(factorint(value).items()) for _ in range(power)]
            if len(factors)<2:continue
            label=f'HR{len(radical_names)}';radical_names.append('?'+label)
            product_value=_nest([f'({p})%R' for p in factors],'*','1')
            product_roots=_nest([f'sqrt ({p})%R' for p in factors],'*','1')
            normalization+=f' assert ({label} : sqrt ({value})%R = ({product_roots})%R) by (replace ({value})%R with ({product_value})%R by ring; rewrite !sqrt_mult by lra; reflexivity);'
        radical_rewrite=('rewrite '+','.join(radical_names)+'; ') if radical_names else ''
        scalar = (normalization + " cbv -[sqrt sin cos IZR INR IPR R1 R0 Cexp Rinv Cinv Cdiv Cmult Cplus Copp Cconj RtoC]; "
                  "autorewrite with C_db; rewrite ?Cinv_sqrt2_proper; repeat rewrite vl_inv_unit_phase; autorewrite with C_db; "
                  "apply c_proj_eq; cbn -[sqrt sin cos IZR INR IPR R1 R0 Rinv]; autorewrite with R_db; repeat rewrite sin_2a; repeat rewrite cos_2a; "
                  + radical_rewrite + "first [ring | field_simplify; ring_simplify; repeat rewrite pown_sqrt by lra; cbn -[sqrt sin cos IZR INR IPR R1 R0 Rinv]; unfold Rsqr in *; first [solve [field] | field_simplify_eq; ring_simplify; repeat rewrite pown_sqrt by lra; cbn -[sqrt sin cos IZR INR IPR R1 R0 Rinv]; nsatz]]")
        wf = "first [solve [auto 30 with wf_db] | solve [show_wf]]"
        return wellformed + " unfold dual; apply mat_equiv_eq; [" + wf + " | " + wf + " | by_cell; " + unfold + scalar + "]."

    def reduction(self):
        return self.classical + " quantitative_assertion binary_measure_pre binary_measure_pre_unguarded " + \
            "quantum_part qpred_denote qpred_subst reg_subst gate_op meas_of resolve_regs resolve_reg " + \
            "gates vl_gates gate_definitions vl_controlled vl_local measurements vl_measurements " + \
            "position i_uu i_mm i_pos dim outcome_index m_op m_count store_update "

    def literal_effect(self, name):
        record=None
        for key, value in self.p.matrix_names.items():
            if value==name:
                record=json.loads(key[0]);break
        if record is None:
            raise Unsupported("No literal matrix for effect replay")
        size=record['rows'];entries=record['entries']
        for block in range(1,size):
            if size % block:continue
            if all(entries[i][j] == (entries[i%block][j%block] if i//block==j//block else 'Integer(0)')
                   for i in range(size) for j in range(size)):
                body='\n'.join(f'| {i}%nat,{j}%nat => {self.p.scalars.entry(entries[i][j])}'
                               for i in range(block) for j in range(block) if entries[i][j]!='Integer(0)')
                return f"""set (small := ((fun i j => match i,j with {body} | _,_ => C0 end) : Square {block})).
 assert (WS : WF_Matrix small) by (unfold small; show_wf).
 assert (EQ : {name} = (I {size//block} ⊗ small)%M).
 {{ {self.matrix_algebra()} }}
 rewrite EQ. apply vl_projector_effect.
 - auto with wf_db.
 - restore_dims. rewrite kron_adjoint, id_adjoint_eq. f_equal. {self.matrix_algebra()}
 - restore_dims. rewrite kron_mixed_product, Mmult_1_l by auto with wf_db.
   f_equal. {self.matrix_algebra()}
"""
        return 'apply vl_projector_effect.\n all: first [solve [auto with wf_db] | solve [show_wf] | idtac].\n all: '+self.matrix_algebra()

    def base_effect(self, assertion):
        specification = self.p.c['specification']
        records = {self.case+'_pre':specification['precondition'],
                   self.case+'_post':specification['postcondition'],
                   self.case+'_inv':specification.get('invariant')}
        record = records.get(assertion)
        if record is None:
            return 'fail 1 "No general effect strategy is implemented for this assertion yet".' 
        relevant = set().union(*(_vars(case['condition']['ast']) for case in record['quantum']['cases']))
        literals=list(dict.fromkeys(self.p.matrix(self.p.c['matrices'][case['matrix']])
                                    for case in record['quantum']['cases']))
        certificates='\n'.join(f'assert (Effect_{m} : is_effect (dim:=dim) {m}). {{ {self.literal_effect(m)} }}' for m in literals)
        choices=' | '.join('exact Effect_'+m for m in literals)
        steps=[];equations=[];values=[]
        for i,v in enumerate(self.p.variables):
            if v['name'] not in relevant:continue
            steps.append(f'destruct (s {i}%nat) as [b{i}|z{i}|r{i}] eqn:V{i}; try destruct b{i};')
            values.append('?V'+str(i))
            for j,value in enumerate(v['domain']):
                if type(value) is int:
                    tag=f'Z{i}_{j}'
                    steps.append(f'try (destruct (Z.eqb z{i} ({value})%Z) eqn:{tag}; [apply Z.eqb_eq in {tag}; subst z{i}|]);')
                    steps.append(f'try (pose proof {tag} as {tag}R; rewrite Z.eqb_sym in {tag}R);')
                    equations.extend(('?'+tag, '?'+tag+'R'))
        rewrite=('rewrite '+','.join(equations)+' in HX;') if equations else ''
        value_rewrite=('rewrite '+','.join(values)+' in HX;') if values else ''
        legacy = f"""intros s X HX;
 {' '.join(steps)}
 cbv [{self.reduction().replace('value_eq', '')}] in HX;
 {value_rewrite} cbn -[sqrt sin cos Cexp Rinv Mmult Mplus adjoint pad_u pad pad_ctrl dual Z.eqb Pos.eqb Bool.eqb] in HX;
 {rewrite} cbn -[sqrt sin cos Cexp Rinv Mmult Mplus adjoint pad_u pad pad_ctrl dual] in HX;
 inversion HX; subst; clear HX;
 try (rewrite ?Mplus_0_l, ?Mplus_0_r);
 first [{choices} | apply vl_effect_zero]
"""
        bucket_steps=[];bucket_facts=[];symmetric=[]
        for i,variable in enumerate(self.p.variables):
            if variable['name'] not in relevant:continue
            branch='idtac'
            for j,value in reversed(list(enumerate(variable['domain']))):
                literal=('v_bool '+str(value).lower()) if type(value) is bool else f'v_int ({value})%Z'
                tag=f'B{i}_{j}'
                branch=f'destruct (value_eq (s {i}%nat) ({literal})) eqn:{tag}; [apply vl_value_eq_true in {tag}|{branch}]'
                symmetric.append(f'try (pose proof {tag} as {tag}R; rewrite vl_value_eq_sym in {tag}R);')
                bucket_facts.extend(('?'+tag,'?'+tag+'R'))
            bucket_steps.append('('+branch+');')
        bucket_rewrite=('rewrite '+','.join(bucket_facts)+' in HX;') if bucket_facts else ''
        protect='value_eq sqrt sin cos Cexp Rinv Mmult Mplus adjoint pad_u pad pad_ctrl dual Z.eqb Pos.eqb Bool.eqb'
        bucket=f"""intros s X HX;
 {' '.join(bucket_steps+symmetric)}
 cbv [{self.reduction().replace('value_eq', '')}] in HX;
 {bucket_rewrite}
 cbn -[{protect}] in HX;
 {bucket_rewrite}
 cbn -[{protect}] in HX;
 cbn [value_eq] in HX;
 inversion HX; subst; clear HX;
 try (rewrite ?Mplus_0_l, ?Mplus_0_r);
 first [{choices} | apply vl_effect_zero]
"""
        return f"""{self.matrix_wellformed()}
 {certificates}
 first [solve [{bucket}] | {legacy}].
"""

    def domain_facts(self):
        facts=[]
        for i,v in enumerate(self.p.variables):
            values=[f'value_eq (s {i}%nat) '+('(v_bool '+str(x).lower()+')' if type(x) is bool else f'(v_int ({x})%Z)') for x in v['domain']]
            condition=_nest(values,'||','false')
            pattern=f'EV{i}'
            for _ in v['domain'][:-1]:pattern=f'[EV{i}|{pattern}]'
            destruct=f'destruct DV{i} as {pattern};' if len(v['domain'])>1 else f'rename DV{i} into EV{i};'
            facts.append(f'assert (A{i} : ({condition})%bool = true). {{ pose proof D{i} as DV{i}; {destruct} cbv [v_{_ident(v["name"])}] in EV{i}; rewrite EV{i}; reflexivity. }}')
        return '\n'.join(facts)

    def projected_names(self, pre):
        wanted='initialization' if pre==self.case+'_pre' and self.p.c['rule']!='Local WP / Conseq' else 'local_triple'
        pair=None
        if '_pair_' in pre:
            index=int(pre.split('_pair_',1)[1].split('_',1)[0])
            wanted='invariant_preserved';pair=self.program_ast['pairs'][index]['label']
        for premise in self.p.c.get('premises',[]):
            if premise['premise']==wanted and (pair is None or premise['pair']==pair):
                relevant=premise.get('evidence',{}).get('derivation',{}).get('side_condition',{}).get('relevant_variables')
                if relevant is not None:
                    # Optimization only: the generated Rocq lemma still
                    # universally quantifies over the whole input store.
                    return set(relevant)
        return {v['name'] for v in self.p.variables}

    def flat_candidates(self, pre, post):
        if self.p.n < 2 or self.p.n > 4:
            return '', '', ''
        from .rocq_flat import FlatWitnesses
        try:
            witnesses=FlatWitnesses(self).boundary(pre,post)
        except (Unsupported, KeyError, ValueError, StopIteration):
            return '', '', ''
        definitions='\n'.join(witnesses.definitions)
        original=self.prefix
        self.prefix+='\n'+definitions
        try:
            arithmetic=self.matrix_algebra()
            wellformed=self.matrix_wellformed()
        finally:
            self.prefix=original
        poses=[]
        for definition in witnesses.definitions:
            match=re.fullmatch(r'Definition (matrix_\d+) : (.*?) := (.*)\.',definition,re.S)
            if not match:raise Unsupported('Unsupported flat matrix declaration')
            poses.append(f'pose ({match[1]} := (({match[3]}) : {match[2]})).')
        proofs=[];names=[]
        for index,(expression,label) in enumerate(witnesses.steps.items()):
            name=f'flat_step_{index}'
            if expression.startswith('dual '):
                proof='unfold dual; restore_dims in *; rewrite '+','.join(names)+'; first [assumption | reflexivity].'
            else:
                proof='first [solve [rewrite ?Mmult_0_l, ?Mmult_0_r, ?Mplus_0_l, ?Mplus_0_r; reflexivity] | '+arithmetic.removesuffix('.')+'].'
            proofs.append(f'assert ({name} : {expression} = {label}). {{ {proof} }}')
            names.append('?'+name)
        simplify='rewrite ?Mplus_0_l, ?Mplus_0_r;'
        rewriting=('repeat progress ('+simplify+' rewrite '+','.join(names)+');') if names else simplify
        positive=[]
        for label in sorted(witnesses.residuals):
            value=witnesses.values[label]
            if clean(value.H-value)==witnesses.zero and clean(value*value-value)==witnesses.zero:
                name='flat_positive_'+label
                positive.append(name)
                certificate='exact psd_zero.' if label=='Zero' else f'apply vl_projector_psd. all: {arithmetic}'
                proofs.append(f'assert ({name} : positive_semidefinite ({label} : Square (2^dim))). {{ {certificate} }}')
        reuse='first ['+' | '.join('exact '+name for name in positive)+' | apply vl_projector_psd]' if positive else 'apply vl_projector_psd'
        return '\n'.join(poses+[wellformed]+proofs),rewriting,reuse

    def boundary(self, pre, post):
        names = self.projected_names(pre)
        flat_proofs, flat_rewrite, flat_positive = self.flat_candidates(pre,post)
        if not flat_positive: flat_positive = 'apply vl_projector_psd'
        facts=self.domain_facts()
        rewrites=','.join('?A'+str(i) for i in range(len(self.p.variables)))
        rewrite_domains=f'rewrite {rewrites} in HX,HY;' if rewrites else '' 
        setup = f"""intros s H.
 assert (HD : holds Sig s domains).
 {{ unfold holds in H |- *;
    cbn [{self.assertions} classical_part pair_guard formula_holds] in H |- *;
    repeat rewrite andb_true_iff in H; tauto. }}
 {self.domain_setup()}
 clear HD.
"""
        classical = self.enumerate_classical(names, 'try discriminate; reflexivity.')
        quantum, quantum_eqs = self.enumerate_quantum(names)
        quantum_rewrite = f'rewrite {quantum_eqs} in HX,HY;' if quantum_eqs else ''
        exposed_rewrite = f'rewrite {quantum_eqs} in *;' if quantum_eqs else ''
        exposed_domains = f'rewrite {rewrites} in *;' if rewrites else ''
        total_pre=self.p.derivation.total(pre)
        total_post=self.p.derivation.total(post)
        return f"""{flat_proofs}
 assert (TP : vl_total Sig {pre}). {{ {total_pre} }}
 assert (TQ : vl_total Sig {post}). {{ {total_post} }}
 split.
 - {setup}{classical}
 - split.
   + intros s H; split; intros _; [exact (TQ s)|exact (TP s)].
   + intros s X Y H HX HY.
     assert (HD : holds Sig s domains).
     {{ unfold holds in H |- *;
        cbn [{self.assertions} classical_part pair_guard formula_holds] in H |- *;
        repeat rewrite andb_true_iff in H; tauto. }}
     {self.domain_setup()}
     {facts}
     clear HD.
     {quantum}
     all: cbv [{self.reduction().replace('value_eq', '')}] in HX,HY;
     {quantum_rewrite}
     {rewrite_domains}
     cbn -[sqrt sin cos Cexp Rinv Mmult Mplus adjoint pad_u pad pad_ctrl dual] in HX,HY;
     {quantum_rewrite}
     {rewrite_domains}
     cbn -[sqrt sin cos Cexp Rinv Mmult Mplus adjoint pad_u pad pad_ctrl dual] in HX,HY;
     inversion HX; inversion HY; try subst X; try subst Y; clear HX HY;
     {exposed_rewrite}
     {exposed_domains}
     cbn -[sqrt sin cos Cexp Rinv Mmult Mplus adjoint pad_u pad pad_ctrl dual] in *;
     repeat match goal with E : Some _ = Some _ |- _ => inversion E; try subst X; try subst Y; clear E end;
     unfold lowner;
     {flat_rewrite}
     {flat_positive}.
     all: {self.matrix_algebra()}
"""

    def candidates(self):
        for field, proposition in self.conditions:
            if proposition == 'wf_interp Sig' and not self.p.indexed:
                yield field, proposition, self.interpretation()
            elif proposition.startswith('well_formed ') and ' separated Sig ' in proposition:
                yield field, proposition, self.program()
            elif 'exists z, eval Sig s' in proposition:
                yield field, proposition, self.nonnegative()
            elif 'no_pair_enabled Sig' in proposition:
                yield field, proposition, self.no_deadlock()
            elif '_rank_pre ' in proposition:
                pre, post = proposition.split()[2:]
                identity = self.identity(post)
                if identity:
                    yield field, 'wf_interp Sig -> ' + proposition, self.decreases(pre, post, identity)
            elif proposition.startswith('wf_assertion Sig '):
                yield field, proposition, self.base_effect(proposition.split()[-1])
            elif proposition.startswith('entails Sig ') and not '_rank_pre ' in proposition and not proposition.split()[2].endswith('_exit'):
                yield field, proposition, self.boundary(*proposition.split()[2:])
            elif proposition.startswith('entails Sig ') and proposition.split()[2].endswith('_exit'):
                pre, post = proposition.split()[2:]
                yield field, proposition, self.exit_entails(pre, post)

    def exit_entails(self, pre, post):
        setup = f'''intros s H. assert (HD : holds Sig s domains).
 {{ unfold holds in H; cbn [{self.assertions} classical_part pair_guard formula_holds] in H.
    rewrite !andb_true_iff in H; tauto. }}
 {self.domain_setup()}
 clear HD.
'''
        names = {v['name'] for v in self.p.variables}
        classical = self.enumerate(names, 'try discriminate; intuition congruence.')
        quantum = f'cbv [{self.assertions} quantum_part qpred_denote formula_holds map].\n'
        quantum += self.enumerate(names, 'try discriminate; rewrite ?Mplus_0_l, ?Mplus_0_r; reflexivity.')
        return f'apply vl_entails_same.\n - {setup}{classical}\n - {setup}{quantum}'

    def identity(self, assertion):
        transform = self.p.derivation.transforms.get(assertion)
        if transform is None:
            return 'apply vl_identity_base.' if assertion.endswith('_rank_post') else None
        kind, *args = transform
        children = [self.identity(q) for q in args]
        if kind not in ('assign', 'if', 'gate') or not all(children):
            return None
        rule = {'assign':'subst', 'if':'cond', 'gate':'gate'}[kind]
        premise = '\n{ exact HI. }' if kind == 'gate' else ''
        return f'apply vl_identity_{rule}.{premise}\n' + '\n'.join('{ '+c+' }' for c in children)

    def decreases(self, pre, post, identity):
        names = {v['name'] for v in self.p.variables}
        setup = f'''intros HI. apply vl_entails_same.
 - intros s H.
   assert (HD : holds Sig s domains).
   {{ unfold holds in H; cbn [{self.assertions} classical_part pair_guard formula_holds] in H.
      rewrite !andb_true_iff in H; exact (proj1 (proj1 (proj1 H))). }}
   assert (HE : value_eq (eval Sig s {self.case}_rank) (s fresh) = true).
   {{ unfold holds in H; cbn [{pre} classical_part formula_holds f_eq evalb eval_bool eval_expr eval
      b_eq r_eq Sig sigma relations i_rl map] in H.
      apply andb_true_iff in H; exact (proj2 H). }}
   apply vl_value_eq_true in HE.
   {self.domain_setup()}
   clear HD.
'''
        classical = self.enumerate(names, 'try discriminate; rewrite <- HE; cbn; reflexivity.')
        return setup + classical + f'''
 - intros s _. assert (HQ : vl_identity Sig {post}).
   {{ {identity} }}
   symmetry. apply HQ.
'''

    def assemble(self, proofs):
        source = self.source
        retained = [text for text,(field,_) in zip(self.fields,self.conditions) if field not in proofs]
        source = source[:self.body_start] + ';\n'.join(retained) + source[self.record_end:]
        for field in proofs:
            if ' : wf_interp Sig -> ' in proofs[field]:
                dependency = next(f for f,p in self.conditions if p == 'wf_interp Sig')
                argument = _lemma_name(dependency) if dependency in proofs else f'({dependency} remaining)'
                term = f'({_lemma_name(field)} {argument})'
            else:
                term = _lemma_name(field)
            source = source.replace(f'({field} remaining)', term)
        insert = source.index('(* This record has NOT')
        source = source[:insert] + self.domains() + '\n'.join(proofs.values()) + '\n' + source[insert:]
        if not retained:
            a = source.index('(* This record has NOT')
            b = source.index('\n}.', a) + 3
            source = source[:a] + source[b:]
            source = source.replace(f'Context (remaining : {self.case}_obligations).', '')
            a=source.index('(* The remaining work, exposed')
            b=source.index('End Parameters.',a)
            source=source[:a]+source[b:]
            source=re.sub(r'\A\(\*.*?\*\)', '(* Automatically proved and checked by Rocq. *)', source, count=1, flags=re.S)
            source += f'\nCheck {self.module}.{self.theorem}.\nPrint Assumptions {self.module}.{self.theorem}.\n'
        return source


def save_rocq_auto(certificate, path, repository=None, *, timeout=180):
    """Synthesize proofs, check each with Rocq, then check and publish the result.

    A failed strategy leaves its condition visible. The return value says
    exactly what was proved and does not conflate partial and complete proofs.
    """
    if timeout <= 0:
        raise ValueError('The proof-attempt timeout must be positive')
    if certificate.get("specification", {}).get("indexed"):
        raise Unsupported("Indexed derivations use save_rocq_goals; automatic discharge currently requires finite domains")
    printer = _Printer(certificate)
    source = printer.render()
    automation = _Automation(printer,source)
    repository = repository or Path.home()/'LocQHL'
    attempts, proofs = [], {}
    with tempfile.TemporaryDirectory(prefix='verilocq_auto_') as temp:
        baseline=Path(temp)/f'Baseline_{Path(temp).name}.v'
        baseline.write_text(source)
        checked=check_rocq_goals(baseline,repository)
        core=Path(checked['log']).parent.parent/'repo'
        trials = core.parent/'attempts'/Path(temp).name
        trials.mkdir(parents=True, exist_ok=True)
        command=[shutil.which('rocq'),'compile','-R',str(core/'third_party/QuantumLib'),'QuantumLib','-Q',str(core/'Core'),'Locqhl.Core']
        for index,(field,proposition,tactic) in enumerate(automation.candidates()):
            lemma=f'Lemma {_lemma_name(field)} : {proposition}.\nProof.\n{tactic}\nQed.\n'
            probe=trials/f'Attempt{index}.v'
            probe.write_text(automation.prefix+automation.domains()+lemma+automation.end)
            try:
                result=subprocess.Popen(command+[str(probe)],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True)
                try:
                    stdout,stderr=result.communicate(timeout=timeout)
                    success=result.returncode==0
                    detail=stdout+stderr
                except subprocess.TimeoutExpired:
                    try: os.killpg(result.pid,signal.SIGKILL)
                    except ProcessLookupError: pass
                    result.communicate()
                    success,detail=False,f'Proof synthesis exceeded {timeout} seconds.'
                except BaseException:
                    try: os.killpg(result.pid,signal.SIGKILL)
                    except ProcessLookupError: pass
                    result.communicate()
                    raise
            except OSError as error:
                success,detail=False,f'Rocq proof process failed: {error}'
            log = probe.with_suffix('.log')
            log.write_text(detail)
            dependencies = [f for f,p in automation.conditions if p == 'wf_interp Sig'] if proposition.startswith('wf_interp Sig -> ') else []
            attempts.append({'condition':field,'proved':success,'dependencies':dependencies,
                             'detail':detail,'source':str(probe),'log':str(log)})
            if success:
                proofs[field]=lemma
        attempted = {a['condition'] for a in attempts}
        for field, _ in automation.conditions:
            if field not in attempted:
                attempts.append({'condition':field,'proved':False,'detail':'No automatic strategy is implemented for this condition yet.'})
        output=Path(temp)/Path(path).name
        output.write_text(automation.assemble(proofs))
        checked=check_rocq_goals(output,repository)
        Path(path).write_text(output.read_text())
    complete=checked['pending_conditions']==0 and checked['open_goals']==0
    return {**checked,'status':'PROOF_CHECKED' if complete else 'AUTOMATION_PARTIAL',
            'proof_complete':complete,'automatically_proved':len(proofs),'attempts':attempts,'path':str(Path(path).resolve())}
