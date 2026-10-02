"""Run the complete hash-bound physical candidate, preserving actual VM refusals."""
import json
from pathlib import Path
import sys
import time
ROOT=next(p for p in Path(__file__).resolve().parents if (p/'lakefile.toml').is_file())
sys.path.insert(0,str(ROOT))
from ftq_vm.symbolic import build,file_sha256,run
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_ge2021_physical_candidate import STAGED


def main():
    receipt=json.loads((STAGED/'system.json').read_text())
    program=STAGED/'GE2021.sysprog'
    if receipt['status']!='PASS' or file_sha256(program)!=receipt['sysprog_sha256']:
        raise ValueError('Complete successful system compilation receipt required')
    exe=build()
    start=time.monotonic()
    actual,code=run(program,exe,inputs=STAGED/'execution.inputs',validate_resources=True,timeout=1800)
    report=dict(status=actual['status'],exit_code=code,wall_seconds=time.monotonic()-start,
                formal_proof=False,full_body_admitted=actual['status']=='RESOURCE_VALIDATED',
                source_variant='Approximate Clifford+T readout with charged encoded outcome memory',
                actual=actual)
    (STAGED/'vm.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:actual[k] for k in ('status','code','message','line','initial_data_qubits',
                    'peak_qubits_upper_bound','runtime_upper_bound_ns') if k in actual}),flush=True)
    return code


if __name__=='__main__': sys.exit(main())
