"""Execute the Rocq preview cells with complete and partial generated files."""
import ast
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


ROOT=Path(__file__).resolve().parents[1]


class NotebookProofDisplayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.notebook=json.loads((ROOT/'Quickstart.ipynb').read_text())
        cls.sources=[''.join(cell['source']) for cell in cls.notebook['cells']]

    def execute_preview(self,name,*,record,complete,compiler=True):
        namespace={}
        exec(compile(self.sources[1],'notebook-setup','exec'),namespace)
        source=(f'Record {name}_obligations : Prop := {{\n pending_fact : True\n}}.\n'
                f'Section Derivation.\nContext (remaining : {name}_obligations).\n' if record else 'Section Derivation.\n')
        source+=f'Lemma {name}_derivable : True.\nProof. exact I. Qed.\nEnd Derivation.\n'
        calls=[]
        class Report:
            def write(self,path):
                path.parent.mkdir(parents=True,exist_ok=True)
                path.write_text(source)
            def save_rocq_auto(self,path,repository,*,timeout):
                calls.append(timeout);self.write(path)
                return {'proof_complete':complete,'attempts':[
                    {'proved':complete,'condition':'pending_fact'}]}
            def save_rocq_goals(self,path):
                self.write(path)
        with tempfile.TemporaryDirectory() as temp:
            home=Path(temp);repository=home/'LocQHL'
            (repository/'Core').mkdir(parents=True)
            (repository/'Core/Rules.v').write_text('')
            namespace.update(ROOT=home,json=json,ROCQ_TIMEOUT=37,
                             rsp_report=Report(),tele_report=Report())
            output=io.StringIO()
            with patch('shutil.which',return_value='rocq' if compiler else None),patch.object(Path,'home',return_value=home),redirect_stdout(output):
                exec(compile(self.sources[6 if name=='rsp' else 14],f'{name}-preview','exec'),namespace)
        self.assertEqual(calls,[37] if compiler else [])
        return output.getvalue()

    def test_complete_and_partial_files_execute_without_missing_record_errors(self):
        for name in ('rsp','tele'):
            with self.subTest(name=name,state='complete'):
                output=self.execute_preview(name,record=False,complete=True)
                self.assertIn('PROOF_CHECKED: all conditions are proved',output)
                self.assertNotIn('INCOMPLETE:',output)
                self.assertNotIn('Context (remaining',output)
            with self.subTest(name=name,state='partial'):
                output=self.execute_preview(name,record=True,complete=False)
                self.assertIn('INCOMPLETE:',output)
                self.assertIn(f'Record {name}_obligations',output)
                self.assertIn(f'Context (remaining : {name}_obligations).',output)
                self.assertNotIn('PROOF_CHECKED: all conditions are proved',output)

    def test_source_and_check_result_must_both_support_complete_display(self):
        for name in ('rsp','tele'):
            for record,complete,compiler in ((True,True,True),(False,False,True),
                                             (False,True,False),(True,False,False)):
                with self.subTest(name=name,record=record,complete=complete,compiler=compiler):
                    output=self.execute_preview(name,record=record,complete=complete,compiler=compiler)
                    self.assertNotIn('PROOF_CHECKED: all conditions are proved',output)
                    self.assertIn('INCOMPLETE:' if record else 'Rocq proof NOT checked as complete.',output)

    def test_builder_and_notebook_display_sources_stay_in_sync(self):
        path=ROOT/'scripts/build_notebook.py';nodes=[]
        for node in ast.parse(path.read_text()).body:
            nodes.append(node)
            if isinstance(node,ast.Assign) and any(isinstance(target,ast.Name) and target.id=='cells' for target in node.targets):
                break
        namespace={'__file__':str(path)}
        exec(compile(ast.Module(body=nodes,type_ignores=[]),str(path),'exec'),namespace)
        for index in (1,6,13,14,16):
            self.assertEqual(self.sources[index],namespace['cells'][index].source)
        self.assertIn('default budget can leave this larger example partial',self.sources[13])


if __name__=='__main__':
    unittest.main()
