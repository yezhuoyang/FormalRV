"""Fresh proof import for exact readout work, reusing an unchanged independent VM audit.

Changing the SysProg, the VM, or the capacity-test generator invalidates that reuse.
No VM observation is used as a Lean premise.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from scripts.system_resource_audit import ProofInputs
from ftq_vm.sysprog import execute, parse_source


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vm-report', type=Path)
    args = parser.parse_args()
    service_path = HERE/'READOUT_SERVICES_AUDIT.json'
    service = json.loads(service_path.read_text(encoding='utf-8'))
    source = HERE/'readout.sysprog'
    assert service['status'] == 'PASS' and service['source_sha256'] == digest(source)
    assert service['all_six_service_axes_proved'] is True
    assert set(service['rejected']) == {'gate_slots_11', 'decoder_slots_0',
        'classical_bandwidth_191', 'routing_bandwidth_11', 'ancilla_bandwidth_19',
        'physical_qubits_2870'}
    # The previous report's Lean inputs may differ: all proof modules are freshly checked
    # below. Reusing VM controls requires their exact generator, VM and source to match.
    vm_inputs = [ROOT/path for path in service['watched_sha256'] if
        Path(path).parts[0] == 'ftq_vm' or Path(path).name == 'audit_readout_services.py']
    assert HERE/'audit_readout_services.py' in vm_inputs
    assert ROOT/'ftq_vm/sysprog.py' in vm_inputs
    for path in vm_inputs:
        assert digest(path) == service['watched_sha256'][str(path.relative_to(ROOT))], path
    observation = (execute(parse_source(source), max_ops=1600000) if args.vm_report is None else
                   json.loads(args.vm_report.read_text(encoding='utf-8')))
    assert observation['status'] == 'PASS' and observation['source_sha256'] == digest(source)
    if args.vm_report is not None:
        relative = str(args.vm_report.resolve().relative_to(ROOT))
        assert digest(args.vm_report) == service['watched_sha256'][relative]
    # Nine 27-round extraction loops, plus three 27-round surgery loops.
    work = 3 * (3*27*4212000 + 27*36000)
    assert work == 1026432000
    assert work//12 == observation['lower_bound_evidence']['service_time_ns']['qubit_routing_bandwidth']
    assert work//12 == 85536000 and work//24 == 42768000
    manifest, data_manifest = HERE/'proofs.json', HERE/'inputs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    inputs = ProofInputs(ROOT, json.loads(data_manifest.read_text(encoding='utf-8')))
    for module in [*service['proofs'], 'FormalRV.Examples.GE2021Readout.ReadoutRoutingWork']:
        inputs.checked(module, ROOT/logs[module])
    for declaration, path in [
        ('FormalRV.Examples.GE2021Readout.Input.resource_source_text', source),
        ('FormalRV.Examples.GE2021Round.Resource.resource_source_text',
         HERE.parent/'GE2021Round/round.sysprog'),
        ('FormalRV.Examples.GE2021Round.RepetitionInput.source_text',
         HERE.parent/'GE2021Round/repetition.sysprog')]:
        inputs.bind_text(declaration, path)
    inputs.watched.update([Path(__file__), service_path, manifest, data_manifest, *vm_inputs])
    if args.vm_report:
        inputs.watched.add(args.vm_report.resolve())
    before = inputs.snapshot()
    started = time.perf_counter()
    count = inputs.independent_import(
        ROOT/'compiler/_scratch/resource-review/GE2021ReadoutWorkImport.lean')
    seconds = time.perf_counter()-started
    after = inputs.snapshot()
    assert before == after, 'proof or audit inputs changed during import'
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='full small-witness readout service admission and exact routing-work lower bound',
        source_sha256=digest(source), routing_work=work, routing_lower_ns=work//12,
        doubled_routing_lower_ns=work//24, service_audit_sha256=digest(service_path),
        reused_vm_controls=True, full_readout_upper_resource_proved=False,
        complete_paper_resource_certificates=0, clean_check_invocations=count,
        fresh_proof_import_seconds=round(seconds, 3), proofs=inputs.modules, watched_sha256=after)
    (HERE/'READOUT_WORK_AUDIT.json').write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({k: report[k] for k in ['status', 'routing_work', 'routing_lower_ns',
        'doubled_routing_lower_ns', 'fresh_proof_import_seconds', 'clean_check_invocations']}, indent=2))


if __name__ == '__main__':
    main()
