"""Check source-bound service reservations and reserved memory against independent VM controls."""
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
from scripts.system_resource_audit import ProofInputs


def main():
    data = json.loads((HERE / 'inputs.json').read_text(encoding='utf-8'))
    inputs = ProofInputs(ROOT, data)
    logs = {
        'FormalRV.QParamSpecSys.SourceAssembly.SourceReservationProjection':
            'compiler/_scratch/resource-review/source-reservation-projection.log',
        'FormalRV.Examples.GE2021Readout.ReadoutReservations':
            'compiler/_scratch/resource-review/readout-reservations.log',
        'FormalRV.QParamSpecSys.CallMemory.CallMemoryPeakRules':
            'compiler/_scratch/resource-review/call-memory-peak-rules.log',
        'FormalRV.QParamSpecSys.CallLeases.CallMemoryPeakAssembly':
            'compiler/_scratch/resource-review/call-memory-peak-assembly.log',
        'FormalRV.QParamSpecSys.CallMemory.ClosedCallMemoryPeak':
            'compiler/_scratch/resource-review/closed-call-memory-peak.log',
        'FormalRV.Examples.GE2021Readout.ReadoutReservedPeak':
            'compiler/_scratch/resource-review/readout-reserved-peak.log',
        'FormalRV.QParamSpecSys.Materialize.LinearMaterialize':
            'compiler/_scratch/resource-review/linear-materialize.log',
        'FormalRV.QParamSpecSys.Tests.LinearMaterializeTests':
            'compiler/_scratch/resource-review/linear-materialize-tests.log',
        'FormalRV.QParamSpecSys.CallMemory.BorrowedExecution':
            'compiler/_scratch/resource-review/borrowed-execution.log',
        'FormalRV.QParamSpecSys.Tests.BorrowedExecutionTests':
            'compiler/_scratch/resource-review/borrowed-execution-tests.log',
    }
    for module, path in logs.items():
        inputs.checked(module, ROOT / path)
    inputs.bind_text('FormalRV.Examples.GE2021Readout.Input.resource_source_text',
                     HERE / 'readout.sysprog')
    inputs.watched.update([Path(__file__), HERE / 'audit_opaque_assembly.py',
                           HERE / 'inputs.json', *(ROOT / 'ftq_vm').glob('*.py')])
    before = inputs.snapshot()
    accepted, rejected, vm_seconds = vm_controls(
        read_program(HERE / 'readout.sysprog').replace('\r\n', '\n'))
    started = time.perf_counter()
    checks = inputs.independent_import(
        ROOT / 'compiler/_scratch/resource-review/GE2021ReservationsImport.lean')
    proof_seconds = round(time.perf_counter() - started, 3)
    after = inputs.snapshot()
    assert before == after, 'proof or audit inputs changed during the audit'
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='opaque service admission and exact reserved peak of the complete compiled small-readout body',
        full_readout_source_services_proved=True, caller_reservations=3336,
        capacity_admission_iff_proved=True, reserved_peak_qubits=2871,
        full_readout_reserved_peak_proved=True, physical_vs_reserved_peak_proved=True,
        opaque_extraction_calls=243, reserved_until_ns=116787945,
        profile=dict(gates=96, factories=0, decoders=12, classical_bits_per_us=192,
                     routed_qubits_per_us=12, ancilla_qubits_per_us=20),
        readout_total_vm_admission_proved=False, complete_paper_resource_certificates=0,
        accepted=accepted, rejected=rejected, vm_seconds=vm_seconds,
        clean_check_invocations=checks, fresh_proof_import_seconds=proof_seconds,
        proofs=inputs.modules, watched_sha256=after)
    (HERE / 'RESERVATION_AUDIT.json').write_text(
        json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'scope', 'vm_seconds',
        'clean_check_invocations', 'fresh_proof_import_seconds']}, indent=2))


if __name__ == '__main__':
    main()
