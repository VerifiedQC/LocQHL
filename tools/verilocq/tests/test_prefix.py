"""Actual-source, scheduler and restart checks for finite-prefix verification."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
import sympy as sp
from verilocq import program, verify_prefix, IndexedDefinitions, Unsupported
from verilocq.indexed import first_acceptance
from verilocq.bbpssw import definitions, example

COIN = '''program FreshCoinRetry {
 process Source { array data; nat cursor; bit measured; bool stopped;
   cursor:=0; stopped:=false; measured:=M[data[cursor]];
   do [] emit: not stopped; wire!measured ->
     if measured=0 then stopped:=true;
     else cursor:=cursor+1; measured:=M[data[cursor]]; fi; od }
 || process Sink { array spare; nat received; bit payload; bool finished;
   received:=0; finished:=false;
   do [] take: not finished; wire?payload ->
     if payload=0 then finished:=true; else received:=received+1; fi; od }
}'''

PIPELINED = '''program PipelinedRetry {
 process Source {array a; nat ka; bit ma; bool doneA;
  ka:=0; doneA:=false; ma:=M[a[ka]];
  do [] send: not doneA; ab!ma ->
    if ma=0 then doneA:=true; else ka:=ka+1; ma:=M[a[ka]]; fi; od}
 || process Relay {array b; nat kb; bit mb; bool doneB,ready;
  kb:=0; doneB:=false; ready:=false;
  do [] receive: not doneB; ab?mb -> ready:=true; if mb=0 then doneB:=true; fi;
  [] accept: ready and doneB; bc!0 -> ready:=false;
  [] retry: ready and not doneB; bc!1 -> kb:=kb+1; ready:=false; od}
 || process Sink {array c; nat kc; bit mc; bool doneC;
  kc:=0; doneC:=false;
  do [] receive: not doneC; bc?mc ->
    if mc=0 then doneC:=true; else kc:=kc+1; fi; od}
}'''

BARRIER = '''program BarrierRetry {
 process Source {array a; nat ka; bit ma,ack; bool doneA,waiting;
  ka:=0; doneA:=false; waiting:=false; ma:=M[a[ka]];
  do [] send: not doneA and not waiting; ab!ma ->
    if ma=0 then doneA:=true; else waiting:=true; fi;
  [] ack: waiting; ca?ack -> ka:=ka+1; waiting:=false; ma:=M[a[ka]]; od}
 || process Relay {array b; nat kb; bit mb; bool doneB,ready;
  kb:=0; doneB:=false; ready:=false;
  do [] receive: not doneB and not ready; ab?mb -> ready:=true; if mb=0 then doneB:=true; fi;
  [] accept: ready and doneB; bc!0 -> ready:=false;
  [] retry: ready and not doneB; bc!1 -> kb:=kb+1; ready:=false; od}
 || process Sink {array c; nat kc; bit mc; bool doneC,owed;
  kc:=0; doneC:=false; owed:=false;
  do [] receive: not doneC and not owed; bc?mc ->
    if mc=0 then doneC:=true; else kc:=kc+1; owed:=true; fi;
  [] ack: owed; ca!0 -> owed:=false; od}
}'''

SCHEDULER_CHOICE = '''program FutureSchedulerChoice {
 process Source {array a; nat ka; bit observed,coinA,replyA,permitA; bool doneA; int pA in 0..3;
  ka:=0; doneA:=false; pA:=0; observed:=M[a[ka]]; H[a[ka]]; coinA:=M[a[ka]];
  do [] sendb: not doneA and pA=0; ab0!observed -> pA:=1;
  [] sendcoin: not doneA and pA=1; ab1!coinA -> pA:=2;
  [] reply: not doneA and pA=2; ba?replyA ->
   if replyA=0 then doneA:=true;
   else ka:=ka+1; observed:=M[a[ka]]; H[a[ka]]; coinA:=M[a[ka]]; pA:=3; fi;
  [] barrier: not doneA and pA=3; ca?permitA -> pA:=0; od}
 || process Relay {array b; nat kb; bit bB,cB,flagB; bool doneB,goodB; int pB in 0..4;
  kb:=0; doneB:=false; goodB:=false; flagB:=0; bB:=0; cB:=0; pB:=0;
  do [] getb: not doneB and pB=0; ab0?bB -> pB:=1;
  [] getcoin: not doneB and pB=1; ab1?cB -> goodB:=(bB=0 and cB=flagB); pB:=2;
  [] ack: not doneB and pB=2; ba![not goodB] -> if goodB then pB:=4; else pB:=3; fi;
  [] choose0: not doneB and pB=3; bc_retry!0 -> flagB:=0; kb:=kb+1; pB:=0;
  [] choose1: not doneB and pB=3; bc_retry!1 -> flagB:=1; kb:=kb+1; pB:=0;
  [] accept: not doneB and pB=4; bc_accept!0 -> doneB:=true; od}
 || process Sink {array c; nat kc; bit tagC; bool doneC,ackC;
  kc:=0; doneC:=false; ackC:=false;
  do [] retry: not doneC and not ackC; bc_retry?tagC -> kc:=kc+1; ackC:=true;
  [] acknowledge: not doneC and ackC; ca!0 -> ackC:=false;
  [] accept: not doneC and not ackC; bc_accept?tagC -> doneC:=true; od}
}'''

def coin_definitions(half=False):
    return IndexedDefinitions(('data','spare'),{'data':'cursor','spare':'received'},
        {'Hit':sp.diag(1,1,0,0)/(2 if half else 1),'Retry':sp.diag(0,0,1,1),'Half':sp.eye(4)/2},
        families=(first_acceptance('Outcome','Hit','Retry'),))

class PrefixTests(unittest.TestCase):
    def coin(self,source=COIN,half=False):
        return verify_prefix(program(source),definitions=coin_definitions(half),family='Outcome',
                             accepted='stopped and finished',target='Half' if half else 'I')
    def test_unrelated_protocol_and_nonprojective_target(self):
        for half in (False,True):
            r=self.coin(half=half);self.assertTrue(r.verified,str(r))
            self.assertGreater(r.evidence['scheduler_alternatives'],1)
            self.assertGreater(r.evidence['restart_configurations'],1)
            self.assertTrue(r.evidence['counter_translation_checked'])
            self.assertTrue(r.evidence['deferred_next_cell_checked'])
            self.assertGreater(r.evidence['frontier_preview_states'],0)
            self.assertFalse(r.evidence['infinite_array_total_correctness'])
    def test_future_messages_cannot_overtake_a_preceding_attempt(self):
        from verilocq.quantum import embed,clean
        bell=sp.ImmutableMatrix([[1,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,1]])/2
        head=sp.ImmutableMatrix(sp.diag(sp.Rational(1,2),sp.Rational(1,2),0,0,0,0,0,0))
        retry=sp.ImmutableMatrix(sp.diag(0,0,0,0,1,1,1,1))
        env=IndexedDefinitions(('a','b','c'),{'a':'ka','b':'kb','c':'kc'},
            {'Head':head,'Retry':retry,'Target':sp.kronecker_product(bell,sp.eye(2))},
            families=(first_acceptance('Seen','Head','Retry'),))
        unsafe=verify_prefix(program(PIPELINED),definitions=env,family='Seen',
            accepted='doneA and doneB and doneC',target='Target')
        self.assertFalse(unsafe.verified)
        self.assertIn('at most two processes',unsafe.detail)
        with self.assertRaises(Unsupported):unsafe.save_rocq_proof('/tmp/not-written-three-party.v')
        # Actual fast schedule: a0=1 sends retry; a1=0 overtakes B-C, so
        # Bell is tested on (a1,b0), not the alleged fresh pair (a1,b1).
        ket=sp.ImmutableMatrix(sp.eye(64)[:,34])  # |100010>, grouped by cell.
        outcome=embed(sp.ImmutableMatrix(sp.diag(0,1)),(0,),6)*embed(sp.ImmutableMatrix(sp.diag(1,0)),(3,),6)*ket
        actual=clean(outcome.H*embed(bell,(3,1),6)*outcome)[0,0]
        alleged=clean(ket.H*(sp.kronecker_product(head,sp.eye(8))+sp.kronecker_product(retry,head))*ket)[0,0]
        self.assertEqual(actual,sp.Rational(1,2));self.assertEqual(alleged,0)
        safe=verify_prefix(program(BARRIER),definitions=env,family='Seen',
            accepted='doneA and doneB and doneC',target='Target')
        self.assertFalse(safe.verified)
        self.assertIn('at most two processes',safe.detail)

    def test_future_coin_cannot_inform_an_old_conflicting_scheduler_choice(self):
        from verilocq.quantum import embed,H,clean
        head=sp.ImmutableMatrix(sp.kronecker_product(sp.diag(sp.Rational(1,2),0),sp.eye(4)))
        retry=sp.ImmutableMatrix(sp.eye(8)-head)
        env=IndexedDefinitions(('a','b','c'),{'a':'ka','b':'kb','c':'kc'},
            {'Head':head,'Retry':retry},families=(first_acceptance('Seen','Head','Retry'),))
        result=verify_prefix(program(SCHEDULER_CHOICE),definitions=env,family='Seen',
            accepted='doneA and doneB and doneC')
        self.assertFalse(result.verified)
        self.assertIn('at most two processes',result.detail)
        # On |100000>, first round rejects. Observing next fair coin before
        # choosing the old flag lets the scheduler choose flag=coin and win
        # both outcomes, although every fixed flag has success effect P0/2.
        ket=sp.ImmutableMatrix(sp.eye(64)[:,32]);actual=0
        for outcome in (0,1):
            branch=embed(sp.ImmutableMatrix(sp.diag(1-outcome,outcome)),(3,),6)*embed(H,(3,),6)*ket
            actual+=clean(branch.H*branch)[0,0]
        alleged=clean(ket.H*(sp.kronecker_product(head,sp.eye(8))+sp.kronecker_product(retry,head))*ket)[0,0]
        self.assertEqual(actual,1);self.assertEqual(alleged,sp.Rational(1,2))
        deterministic='\n'.join(line for line in SCHEDULER_CHOICE.splitlines() if '[] choose1:' not in line)
        safe=verify_prefix(program(deterministic),definitions=env,family='Seen',
            accepted='doneA and doneB and doneC')
        self.assertFalse(safe.verified)
        self.assertIn('at most two processes',safe.detail)

    def test_three_process_limit_also_counts_a_classical_only_relay(self):
        source=BARRIER.replace('array b; nat kb; ','').replace('kb:=0; ','').replace('kb:=kb+1; ','')
        bell=sp.ImmutableMatrix([[1,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,1]])/2
        env=IndexedDefinitions(('a','c'),{'a':'ka','c':'kc'},
            {'Head':sp.diag(sp.Rational(1,2),0,0,0),'Retry':sp.diag(0,0,1,1),'Target':bell},
            families=(first_acceptance('Seen','Head','Retry'),))
        result=verify_prefix(program(source),definitions=env,family='Seen',
            accepted='doneA and doneB and doneC',target='Target')
        self.assertFalse(result.verified)
        self.assertIn('at most two processes',result.detail)

    def test_two_process_protocol_can_have_a_classical_only_receiver(self):
        source=COIN.replace('array spare; nat received; ','').replace('received:=0; ','').replace('else received:=received+1;', 'else skip;')
        env=IndexedDefinitions(('data',),{'data':'cursor'},
            {'Hit':sp.diag(1,0),'Retry':sp.diag(0,1)},
            families=(first_acceptance('Outcome','Hit','Retry'),))
        result=verify_prefix(program(source),definitions=env,family='Outcome',
            accepted='stopped and finished')
        self.assertTrue(result.verified,str(result))
        self.assertEqual(result.evidence['source_process_limit'],2)

    def test_received_counter_cannot_fake_a_translated_fresh_attempt(self):
        source='''program CounterReceive {
 process Source {array data; nat cursor; bit measured; bool stopped,indexed;
  cursor:=0; stopped:=false; indexed:=false; measured:=M[data[cursor]];
  do [] index: not stopped and not indexed; indexwire!0 -> indexed:=true;
  [] emit: not stopped and indexed; wire!measured ->
    if measured=0 then stopped:=true;
    else cursor:=cursor+1; indexed:=false; measured:=M[data[cursor]]; fi; od}
 || process Sink {array spare; nat received; bit payload; bool finished,got;
  received:=0; finished:=false; got:=false;
  do [] index: not finished and not got; indexwire?received -> got:=true;
  [] take: not finished and got; wire?payload -> H[spare[received]];
    if payload=0 then finished:=true;
    else received:=received+1; got:=false; fi; od}
}'''
        # This source previously VERIFIED: after restart, receiving literal 0
        # appeared to preserve the normalized counter, while the real source
        # reset a positive counter and reused an old quantum cell.
        plus=sp.ImmutableMatrix([[1,1],[1,1]])/2
        bell=sp.ImmutableMatrix([[1,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,1]])/2
        env=IndexedDefinitions(('data','spare'),{'data':'cursor','spare':'received'},
            {'Head':sp.ImmutableMatrix(sp.kronecker_product(sp.diag(1,0),plus))/2,
             'Retry':sp.ImmutableMatrix(sp.diag(0,0,1,1)),'Bell':bell},
            families=(first_acceptance('Observed','Head','Retry'),))
        result=verify_prefix(program(source),definitions=env,family='Observed',
                             accepted='stopped and finished',target='Bell')
        self.assertFalse(result.verified)
        self.assertEqual(result.status,'INCOMPLETE')
        self.assertIn('Communication may not overwrite a current counter',result.detail)
        # |1001> exposes the mathematical error in the old normalization:
        # the real second attempt reuses spare0; the alleged family frames spare1.
        from verilocq.quantum import embed,H,clean
        ket=sp.ImmutableMatrix(sp.eye(16)[:,9])
        kraus=embed(H,(1,),4)*embed(sp.ImmutableMatrix(sp.diag(1,0)),(2,),4)*embed(H,(1,),4)*embed(sp.ImmutableMatrix(sp.diag(0,1)),(0,),4)
        actual=clean(ket.H*kraus.H*embed(bell,(2,1),4)*kraus*ket)[0,0]
        expected=clean(ket.H*(sp.kronecker_product(env.matrices['Head'],sp.eye(4))+sp.kronecker_product(env.matrices['Retry'],env.matrices['Head']))*ket)[0,0]
        self.assertEqual(actual,sp.Rational(1,2))
        self.assertEqual(expected,sp.Rational(1,4))
        safe=source.replace('bit payload;','bit payload,indexmsg;').replace('indexwire?received','indexwire?indexmsg')
        self.assertTrue(verify_prefix(program(safe),definitions=env,family='Observed',
                                     accepted='stopped and finished',target='Bell').verified)

    def test_measurement_counter_writes_are_rejected_in_every_local_position(self):
        env=IndexedDefinitions(('q',),{'q':'k'},{'Head':sp.diag(1,0),'Retry':sp.diag(0,1)},
                               families=(first_acceptance('Observed','Head','Retry'),))
        for body in ('k:=M[q[k]];', 'if true then k:=M[q[k]]; else skip; fi;'):
            source='program CounterMeasure {process Owner {array q; nat k; k:=0; '+body+'}}'
            result=verify_prefix(program(source),definitions=env,family='Observed',accepted='true')
            self.assertFalse(result.verified)
            self.assertIn('Measurement may not overwrite a current counter',result.detail)
        for source in (COIN.replace('measured:=M[data[cursor]]','cursor:=M[data[cursor]]'),
                       COIN.replace('cursor:=cursor+1; measured:=M[data[cursor]]',
                                    'cursor:=cursor+1; if true then cursor:=M[data[cursor]]; else skip; fi')):
            result=self.coin(source)
            self.assertFalse(result.verified)
            self.assertIn('Measurement may not overwrite a current counter',result.detail)

    def test_changed_instrument_and_stopped_counter(self):
        for source in (COIN.replace('measured:=M[data[cursor]]','H[data[cursor]]; measured:=M[data[cursor]]'),
                       COIN.replace('cursor:=cursor+1','cursor:=cursor')):
            self.assertFalse(self.coin(source).verified)
    def test_absolute_counter_and_proof_parameter_observation(self):
        self.assertFalse(self.coin(COIN.replace('not stopped; wire!','not stopped and cursor<2; wire!')).verified)
        env=coin_definitions();env.parameters={'bound':1}
        r=verify_prefix(program(COIN),definitions=env,family='Outcome',accepted='stopped and finished and bound=1')
        self.assertFalse(r.verified)
    def test_operational_proof_parameter_reads_are_rejected_by_source_validation(self):
        env=coin_definitions();env.parameters={'bound':1}
        source=COIN.replace('not stopped; wire!','not stopped and bound=1; wire!')
        with self.assertRaises(Unsupported):
            verify_prefix(program(source),definitions=env,family='Outcome',accepted='stopped and finished')

    def test_counter_initialization_dominates_quantum_access(self):
        for source in (COIN.replace('cursor:=0;',''),COIN.replace('cursor:=0;','X[data[cursor]]; cursor:=0;')):
            self.assertFalse(self.coin(source).verified)
    def test_observation_scratch_is_not_fixed_to_default(self):
        env=IndexedDefinitions(('q',),{'q':'k'},{'Hit':sp.eye(2),'Retry':sp.zeros(2)},
                               families=(first_acceptance('F','Hit','Retry'),))
        for init,valid in (('',False),('mark:=false;',True),('mark:=true;',False)):
            source=f'program Scratch {{ process Owner {{ array q; nat k; bool mark; k:=0; {init} X[q[k]]; }} }}'
            r=verify_prefix(program(source),definitions=env,family='F',accepted='not mark')
            self.assertEqual(r.verified,valid,str(r))
    def test_bbpssw_both_targets_and_missing_gate(self):
        for family,target in (('E_pass','I'),('E_good','Bell')):
            for omitted,valid in ((None,True),('Alice',False)):
                r=verify_prefix(example(omitted),definitions=definitions(),family=family,
                                accepted='doneA and doneB',target=target)
                self.assertEqual(r.verified,valid,str(r))
    def test_changed_evidence_fails_replay(self):
        r=self.coin();attempt,_,_=r._proof
        node=next(n for n in attempt.nodes if n['kind']=='steps')
        node['effects']=(attempt.identity,attempt.identity)
        with self.assertRaises(Unsupported):attempt.replay()
    def test_process_limit_is_rechecked_before_export(self):
        from dataclasses import replace
        r=self.coin();attempt,_,_=r._proof
        attempt.schema=replace(attempt.schema,processes=attempt.schema.processes+(attempt.schema.processes[0],))
        with tempfile.TemporaryDirectory() as temp:
            destination=Path(temp)/'Unsupported.v'
            destination.write_text('preserve original output')
            with self.assertRaisesRegex(Unsupported,'at most two processes'):
                r.save_rocq_proof(destination)
            self.assertEqual(destination.read_text(),'preserve original output')
    def test_forged_status_cannot_export(self):
        r=self.coin(COIN.replace('cursor:=cursor+1','cursor:=cursor'));r.status='VERIFIED'
        with self.assertRaises(Unsupported):r.save_rocq_proof('/tmp/not-written.v')
    def test_actual_source_controller_proof_is_closed_and_scoped(self):
        repository=Path(os.environ.get('LOCQHL_ROCQ',str(Path.home()/'LocQHL')))
        if not shutil.which('rocq') or not (repository/'third_party/QuantumLib/Quantum.vo').is_file():
            self.skipTest('Set LOCQHL_ROCQ to a built repository')
        with tempfile.TemporaryDirectory() as temp:
            destination=Path(temp)/'FreshRetryProof.v'
            checked=self.coin(half=True).save_rocq_proof(destination,repository)
            self.assertEqual(checked['status'],'PREFIX_PROOF_CHECKED')
            self.assertTrue(checked['proof_complete'])
            self.assertEqual(checked['proof_scope'],'extracted finite restart controller first-hit mass')
            source=destination.read_text()
            for text in ('remaining', 'Admitted.', 'Axiom '):
                self.assertNotIn(text,source)
            self.assertIn('Theorem first_hit_mass',source)
            before=source
            with self.assertRaises(Unsupported):
                self.coin(COIN.replace('cursor:=cursor+1','cursor:=cursor')).save_rocq_proof(destination,repository)
            self.assertEqual(destination.read_text(),before)

    def test_generic_controller_tensor_and_trace_proofs_compile(self):
        repository=Path(os.environ.get('LOCQHL_ROCQ',str(Path.home()/'LocQHL')))
        if not shutil.which('rocq') or not (repository/'third_party/QuantumLib/Quantum.vo').is_file():
            self.skipTest('Set LOCQHL_ROCQ to a built repository')
        source='''From Stdlib Require Import Lists.List Reals.Reals Lia.
From QuantumLib Require Import Matrix Quantum Complex.
Import ListNotations. Local Open Scope matrix_scope.
'''+(Path(__file__).resolve().parents[1]/'verilocq/proofs/prefix.v.inc').read_text()
        with tempfile.TemporaryDirectory() as temp:
            p=Path(temp)/'PrefixLibrary.v';p.write_text(source)
            r=subprocess.run(['rocq','compile','-R',str(repository/'third_party/QuantumLib'),'QuantumLib',str(p)],capture_output=True,text=True)
            self.assertEqual(r.returncode,0,r.stdout+r.stderr)

if __name__=='__main__':unittest.main()
