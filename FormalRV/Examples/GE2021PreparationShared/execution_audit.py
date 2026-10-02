"""Bind the composed preparation caller's Lean resource proofs to a fresh independent VM run."""
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.system_resource_audit import ProofInputs, digest
from ftq_vm.sysprog import execute, parse_source
from relocation_audit import compact


def unchanged(path):
    evidence = json.loads(path.read_text(encoding='utf-8'))
    assert evidence['status'] == 'PASS', ('failed prerequisite', str(path))
    for name, expected in evidence['inputs_sha256'].items():
        assert digest(ROOT / name) == expected, ('stale prerequisite', str(path), name)
    return evidence


def main():
    started = time.monotonic()
    output = HERE / 'EXECUTION_AUDIT.json'
    report = dict(status='RUNNING', full_GE2021_resource_theorem=False,
                  composed_two_call_lean_certificate=False,
                  canonical_full_file_vm_certificate=False)
    output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    try:
        previous_path = HERE / 'CALLER_AUDIT.json'
        previous = unchanged(previous_path)
        baseline_path = HERE / 'RELOCATION_VM_AUDIT.json'
        baseline = unchanged(baseline_path)
        assert len(baseline['negative_controls']) == 11
        catalog = HERE / 'source_inputs.json'
        proofs = ProofInputs(ROOT, json.loads(catalog.read_text(encoding='utf-8')), previous_path)
        manifest = HERE / 'execution_proofs.json'
        for module, log in json.loads(manifest.read_text(encoding='utf-8')).items():
            proofs.checked(module, ROOT / log)
        names = {name for values in proofs.modules.values() for name in values}
        required = {'CallerTrace.source', 'CallerRegisters.actual', 'CallerProtocol.execution',
                    'CallerPhysical.released', 'CallerExecution.actual', 'CallerExecution.peak',
                    'CallerLowerBounds.routing_capacity_floor', 'CallerFile.physical',
                    'CallerFile.written_lower', 'CallerFile.every_schedule',
                    'CallerFile.realized_bounds', 'CallerFile.all_machine_services',
                    'CallerFile.all_call_reservations', 'CallerExclusion.quantum_exclusion',
                    'CallerCertificate.certificate', 'CallerCertificate.realized_lower',
                    'CallerCertificate.all_returns', 'CallerCertificate.ssa', 'CallerSSA.actual'}
        assert {'FormalRV.Examples.GE2021PreparationShared.' + name for name in required} <= names
        for module, filename in (('Input', 'input.sysprog'), ('RetainedInput', 'retained.sysprog'),
                                 ('RelocationInput', 'relocated.sysprog')):
            proofs.bind_text(f'FormalRV.Examples.GE2021PreparationShared.{module}.resource_source_text',
                            f'FormalRV/Examples/GE2021PreparationShared/{filename}')
        proofs.watched.update(ROOT / path for path in previous['inputs_sha256'])
        proofs.watched.update([Path(__file__), previous_path, baseline_path, catalog, manifest])
        before = proofs.snapshot()
        print(f'Prerequisite hashes matched; independently checking {len(names)} declarations',
              flush=True)
        import_started = time.monotonic()
        clean = proofs.independent_import(ROOT / 'compiler/_scratch/resource-review/execution-import.lean')
        import_seconds = round(time.monotonic() - import_started, 3)
        print(f'PASS: {len(names)} declarations, {clean} clean checks, three source bindings', flush=True)
        print('Fresh VM execution of the complete two-call source', flush=True)
        vm_started = time.monotonic()
        result = execute(parse_source(HERE / 'relocated.sysprog'))
        vm_seconds = round(time.monotonic() - vm_started, 3)
        assert tuple(result[k] for k in ('operations', 'peak_qubits', 'reserved_peak_qubits',
            'final_time_ns', 'reserved_until_ns')) == (333738, 1358, 1358, 22792727, 22792727)
        assert not result['missing_public_interfaces']
        assert result['lower_bound_evidence']['service_time_ns']['qubit_routing_bandwidth'] == 19487000
        assert before == proofs.snapshot(), 'inputs changed during Lean or VM checking'
        report.update(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
            composed_two_call_lean_certificate=True,
            canonical_full_file_vm_certificate=True, historical_ssa=True,
            source_linked_physical_protocol_execution=True, exact_file_witness=True,
            all_caller_service_axes=True, source_completion=True, virtual_register_bounds=True,
            scheduling_independent_lower_bounds=True, inhabited_lower_bound_class=True,
            scope='Exact parsed two-call preparation source: canonical VM certificate, '
                  'source exclusion, SSA, registers, written upper and universal lower bounds',
            lower_qubits=729, upper_qubits=1358, lower_runtime_ns=19487000,
            upper_runtime_ns=22792727, all_returned_qubits_released=True,
            checked_declarations=len(names), clean_checks=clean, proofs=proofs.modules,
            fresh_vm=compact(result), negative_controls=baseline['negative_controls'],
            negative_control_evidence='RELOCATION_VM_AUDIT.json; all recorded input hashes matched',
            remaining='cPrepMasked surgery; arithmetic/factory families; '
                      'whole GE2021 resource theorem.',
            inputs_sha256=before, elapsed_seconds=round(time.monotonic()-started, 3),
            stage_seconds=dict(independent_lean_import=import_seconds, fresh_vm=vm_seconds))
        print('PASS: non-vacuous lower/upper bounds; VM: 1358 qubits, 22792727 ns', flush=True)
    except BaseException as error:
        report.update(status='FAIL', error=str(error))
        raise
    finally:
        output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
