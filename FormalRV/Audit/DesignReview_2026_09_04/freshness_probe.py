"""Demonstrate untracked elaboration-time IO in an isolated temporary Lake project.

Does not edit FormalRV source, Lake configuration, artifacts, or build caches.
"""
import json
import os
import pathlib
import subprocess
import tempfile

OUT = pathlib.Path(__file__).resolve().parent
ROOT = OUT.parents[2]
WORK = pathlib.Path(tempfile.mkdtemp(prefix='FormalRVDesignReviewFreshness-'))
(WORK/'lean-toolchain').write_text((ROOT/'lean-toolchain').read_text(),encoding='utf-8')
(WORK/'lakefile.toml').write_text('name = "Fixture"\ndefaultTargets = ["Fixture"]\n[[lean_lib]]\nname = "Fixture"\n',encoding='utf-8')
(WORK/'Fixture.lean').write_text('''import Lean
open Lean Elab Command
set_option autoImplicit false
elab "read_value" : command => do
  let contents ← IO.FS.readFile "payload.txt"
  let nm := mkIdent `frozen
  elabCommand (← `(def $nm : String := $(quote contents)))
read_value
example : frozen = "before" := rfl
''',encoding='utf-8')
(WORK/'payload.txt').write_text('before',encoding='utf-8')
results=[]
def run(stage,args):
    p=subprocess.run(args,cwd=WORK,capture_output=True,text=True,encoding='utf-8',
                     errors='replace',timeout=60,env={**os.environ,'LEAN_NUM_THREADS':'2'})
    results.append({'stage':stage,'command':args,'exit_code':p.returncode,
                    'output':p.stdout+p.stderr})
    return p.returncode
if run('initial_build',['lake','build']) == 0:
    (WORK/'payload.txt').write_text('after',encoding='utf-8')
    run('build_after_payload_edit',['lake','build'])
    run('direct_elaboration_after_payload_edit',['lake','env','lean','Fixture.lean'])
    trace = (WORK/'.lake/build/lib/lean/Fixture.trace').resolve()
    assert trace.is_relative_to(WORK.resolve())
    trace.unlink(missing_ok=True)
    run('build_after_trace_refresh',['lake','--no-cache','build'])
result={'temporary_fixture':str(WORK),'results':results}
(OUT/'FreshnessProbe.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result,indent=2))
