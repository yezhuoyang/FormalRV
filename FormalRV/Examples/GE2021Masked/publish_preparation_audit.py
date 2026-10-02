"""Link a private proof audit to the unchanged sources in the shared workspace.

Compiled artifacts stay private. The published pointer is not a main-workspace
build cache: it names the exact audited workspace and checks both its proof inputs
and every corresponding Lean/program source before reporting success.
"""
from datetime import datetime, timezone
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.system_resource_audit import digest


def main():
    workspace = ROOT / '.proof-ge2021'
    relative = Path('FormalRV/Examples/GE2021Masked/PREPARATION_PROOF_AUDIT.json')
    report_path = workspace / relative
    report = json.loads(report_path.read_text(encoding='utf-8'))
    assert report['status'] == 'PASS'
    assert report['complete_preparation_public_certificate']
    assert not report['full_GE2021_resource_theorem']
    assert not report['complete_cPrepMasked_lean_certificate']
    shared = {}
    for name, expected in report['inputs_sha256'].items():
        assert digest(workspace / name) == expected, ('changed private proof input', name)
        if Path(name).suffix in {'.lean', '.qec', '.sysprog', '.machine', '.sysspec'}:
            assert digest(ROOT / name) == expected, ('shared source differs from proved source', name)
            shared[name] = expected
    assert report['source_sha256'] == digest(HERE / 'contracted.sysprog')
    result = dict(format='FormalRV.isolated-resource-audit.v1', status='PASS',
        checked_at=datetime.now(timezone.utc).isoformat(),
        scope=report['scope'], artifact_workspace=str(workspace), proof_report=str(report_path),
        proof_report_sha256=digest(report_path), shared_sources_sha256=shared,
        complete_preparation_public_certificate=True,
        full_GE2021_resource_theorem=False, complete_cPrepMasked_lean_certificate=False,
        source_sha256=report['source_sha256'], clean_checks=report['clean_checks'],
        lower_qubits=report['lower_qubits'], upper_qubits=report['upper_qubits'],
        lower_runtime_ns=report['lower_runtime_ns'], upper_runtime_ns=report['upper_runtime_ns'])
    (HERE / 'PREPARATION_PROOF_SNAPSHOT.json').write_text(json.dumps(result, indent=2)+'\n',
                                                      encoding='utf-8')
    print(json.dumps({key: result[key] for key in ['status', 'clean_checks', 'artifact_workspace']}))


if __name__ == '__main__':
    main()
