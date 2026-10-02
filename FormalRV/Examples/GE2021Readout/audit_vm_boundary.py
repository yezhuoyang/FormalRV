"""Audit whole small-readout VM admission, including the enclosing opaque call."""
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program
from FormalRV.Examples.GE2021Readout.audit_opaque_assembly import vm_controls
from ftq_vm.sysprog import execute, parse_source
from scripts.system_resource_audit import ProofInputs


def main():
    manifest = HERE / 'vm_boundary_proofs.json'
    inputs = ProofInputs(ROOT, json.loads((HERE / 'inputs.json').read_text(encoding='utf-8')))
    for module, log in json.loads(manifest.read_text(encoding='utf-8')).items():
        inputs.checked(module, ROOT / log)
    source = HERE / 'readout.sysprog'
    inputs.bind_text('FormalRV.Examples.GE2021Readout.Input.resource_source_text', source)
    inputs.watched.update([Path(__file__), manifest, HERE / 'inputs.json',
                           HERE / 'audit_opaque_assembly.py', *(ROOT / 'ftq_vm').glob('*.py')])
    before = inputs.snapshot()
    print('Fresh proof inputs checked; auditing the complete readout in the independent VM.', flush=True)
    started = time.perf_counter()
    full = execute(parse_source(source), max_ops=2000000)
    expected = dict(operations=1481505, peak_qubits=2871, reserved_peak_qubits=2871,
                    final_time_ns=107127345, reserved_until_ns=116787945)
    assert full['status'] == 'PASS', full
    assert all(full[key] == value for key, value in expected.items()), full
    print('Full VM execution passed; checking the smaller machine and lifetime controls.', flush=True)
    accepted, rejected, controls_seconds = vm_controls(read_program(source).replace('\r\n', '\n'))
    vm_seconds = round(time.perf_counter() - started, 3)
    print('VM controls passed; independently importing and checking the saved Lean declarations.', flush=True)
    started = time.perf_counter()
    checks = inputs.independent_import(
        ROOT / 'compiler/_scratch/resource-review/GE2021VMBoundaryImport.lean')
    import_seconds = round(time.perf_counter() - started, 3)
    after = inputs.snapshot()
    assert before == after, 'proof, source, or VM inputs changed during the audit'
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='full canonical VM resource admission of the complete compiled small-readout file',
        resource_theorem='FormalRV.Examples.GE2021Readout.ReadoutVM.certificate',
        full_file_vm_admission_proved=True, complete_paper_resource_certificates=0,
        rsa2048_workload_proved=False, source_sha256=full['source_sha256'],
        missing_public_interfaces=full['missing_public_interfaces'],
        public_interface_review_complete=not full['missing_public_interfaces'],
        authored_budget=dict(qubits=2916, runtime_ns=721740000),
        authored_minimum=dict(qubits=2187, runtime_ns=12700),
        proved_upper=dict(qubits=2871, physical_completion_ns=107127345,
                          opaque_return_ns=116787945),
        scheduling_independent_lower=dict(resident_qubits=2187, routing_time_ns=85536000),
        physical_and_reserved_vm=expected, machine=full['machine'],
        service_peaks=full['service_peaks'], reserved_service_peaks=full['reserved_service_peaks'],
        accepted=accepted, rejected=rejected, vm_seconds=vm_seconds,
        controls_seconds=controls_seconds, fresh_import_seconds=import_seconds,
        clean_check_invocations=checks, proofs=inputs.modules, watched_sha256=after)
    (HERE / 'VM_BOUNDARY_AUDIT.json').write_text(
        json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'scope', 'vm_seconds',
        'fresh_import_seconds', 'clean_check_invocations', 'public_interface_review_complete']}, indent=2))


if __name__ == '__main__':
    main()
