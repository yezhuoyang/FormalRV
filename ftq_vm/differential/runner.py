"""Run a VM binary on a listing text in one of the four configurations."""
import json
import os
import subprocess
import tempfile
from pathlib import Path

# (name, measured-services mode, --classical-memory)
CONFIGS = (('default', False, False), ('measured', True, False),
           ('default+cm', False, True), ('measured+cm', True, True))
# fields that describe the run, not the program
WORK_FIELDS = ('cpu_seconds', 'summary_nodes_visited', 'cached_gadget_instances', 'summary_cache_hits',
               'source', 'source_sha256', 'vm_source_sha1', 'vm_symsum_sha1', 'inferred_gadget_specs')
_SWITCHES = ('FORMALRV_VM_ACTUAL_SERVICES', 'FORMALRV_VM_ABSTRACT_TABLE_ARGS', 'FORMALRV_VM_DIAG', 'FORMALRV_VM_NO_REUSE',
             'FORMALRV_VM_NO_PARAM', 'FORMALRV_VM_TRIP_BY_TRIP', 'FORMALRV_VM_STAIRCASE_GROUPS', 'FORMALRV_VM_CACHE_LIMIT')


def run(exe, text, config='default', inputs=None, switches=None, timeout=300, extra=()):
    """The VM's JSON report (work fields removed) for `text`. `switches`: environment switches to set."""
    measured, cm = {name: (m, c) for name, m, c in CONFIGS}[config]
    env = dict(os.environ)
    for v in _SWITCHES:
        env.pop(v, None)
    if measured:
        env['FORMALRV_VM_ACTUAL_SERVICES'] = '1'
    env.update(switches or {})
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / 'case.sysprog'
        p.write_text(text, encoding='utf-8', newline='')
        args = [str(Path(exe).resolve()), str(p), '--json', '--validate-resources'] + (['--classical-memory'] if cm else []) + list(extra)
        if inputs is not None:
            v = Path(d) / 'case.inputs'
            v.write_text(inputs, encoding='utf-8', newline='')
            args += ['--inputs', str(v)]
        try:
            r = subprocess.run(args, capture_output=True, env=env, timeout=timeout)
            j = json.loads(r.stdout.decode('utf-8', 'replace'))
        except subprocess.TimeoutExpired:
            j = {'status': 'TIMEOUT', 'code': 'TIMEOUT'}
        except Exception:
            j = {'status': 'NOJSON', 'code': 'NOJSON'}
    return {k: v for k, v in j.items() if k not in WORK_FIELDS}


def validated(report):
    return report.get('status') == 'RESOURCE_VALIDATED'


def verdict(report):
    return 'ok' if validated(report) else str(report.get('code') or report.get('status'))
