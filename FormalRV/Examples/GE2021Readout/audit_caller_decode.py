"""Freshly check caller decoder proofs and reuse only unchanged full-readout VM evidence."""
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.system_resource_audit import ProofInputs, digest


def main():
    manifest, data_manifest = HERE/'proofs.json', HERE/'inputs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    inputs = ProofInputs(ROOT, json.loads(data_manifest.read_text(encoding='utf-8')))
    for name in ['CallerFinalizationGeometry', 'CallerDecodeAdmission']:
        module = 'FormalRV.Examples.GE2021Readout.'+name
        inputs.checked(module, ROOT/logs[module])
    for declaration, path in [
        ('FormalRV.Examples.GE2021Readout.Input.resource_source_text', HERE/'readout.sysprog'),
        ('FormalRV.Examples.GE2021Round.Resource.resource_source_text',
         HERE.parent/'GE2021Round/round.sysprog'),
        ('FormalRV.Examples.GE2021Round.RepetitionInput.source_text',
         HERE.parent/'GE2021Round/repetition.sysprog')]:
        inputs.bind_text(declaration, path)
    service_path = HERE/'READOUT_SERVICES_AUDIT.json'
    services = json.loads(service_path.read_text(encoding='utf-8'))
    assert services['status'] == 'PASS'
    assert services['source_sha256'] == digest(HERE/'readout.sysprog')
    vm_paths = [HERE/'readout.sysprog', HERE/'audit_readout_services.py',
                *(ROOT/'ftq_vm').glob('*.py')]
    for path in vm_paths:
        assert services['watched_sha256'][str(path.relative_to(ROOT))] == digest(path), path
    observed = services['positive']['tight_full_readout']
    assert tuple(observed[k] for k in ('operations', 'peak_qubits', 'final_time_ns')) == (
        1481505, 2871, 107127345)
    assert observed['service_peaks']['classical_data_bandwidth'] == 192
    assert observed['service_peaks']['decoders'] == 1
    inputs.watched.update([*vm_paths, service_path, manifest, data_manifest, Path(__file__)])
    before = inputs.snapshot()
    started = time.perf_counter()
    checks = inputs.independent_import(
        ROOT/'compiler/_scratch/resource-review/GE2021CallerDecodeImport.lean')
    seconds = round(time.perf_counter()-started, 3)
    after = inputs.snapshot()
    assert before == after, 'proof or audit input changed during the audit'
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='actual finalization coordinates and first final decoder protocol admission',
        full_readout_upper_resource_proved=False, complete_paper_resource_certificates=0,
        clean_check_invocations=checks, fresh_proof_import_seconds=seconds,
        reused_vm_controls=True, vm_audit_sha256=digest(service_path),
        full_readout_vm_observation=observed, proofs=inputs.modules, watched_sha256=after)
    (HERE/'CALLER_DECODE_AUDIT.json').write_text(json.dumps(report, indent=2)+'\n',
                                              encoding='utf-8')
    print(json.dumps({k: report[k] for k in ['status', 'scope', 'clean_check_invocations',
        'fresh_proof_import_seconds']}, indent=2))


if __name__ == '__main__':
    main()
