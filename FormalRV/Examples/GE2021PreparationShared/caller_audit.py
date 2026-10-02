"""Check opaque caller ownership and service composition against the actual two-call VM.

This gate does not claim the enclosing physical/protocol certificate or the whole GE2021 theorem.
"""
import argparse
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


def main(reuse_audit):
    started = time.monotonic()
    output = HERE / 'CALLER_AUDIT.json'
    report = dict(status='RUNNING', full_GE2021_resource_theorem=False,
                  composed_two_call_lean_certificate=False,
                  source_linked_caller_ownership=False, all_caller_service_axes=False,
                  canonical_source_admission=False, source_completion=False,
                  exact_file_witness=False)
    output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    try:
        baseline_path = HERE / 'RELOCATION_VM_AUDIT.json'
        baseline = json.loads(baseline_path.read_text(encoding='utf-8'))
        assert baseline['status'] == 'PASS' and len(baseline['negative_controls']) == 11
        for path, expected in baseline['inputs_sha256'].items():
            assert digest(ROOT / path) == expected, ('stale negative-control evidence', path)
        catalog = HERE / 'source_inputs.json'
        proofs = ProofInputs(ROOT, json.loads(catalog.read_text(encoding='utf-8')), reuse_audit)
        for filename in ('boundary_proofs.json', 'caller_proofs.json'):
            manifest = HERE / filename
            for module, log in json.loads(manifest.read_text(encoding='utf-8')).items():
                proofs.checked(module, ROOT / log)
            proofs.watched.add(manifest)
        names = {name for values in proofs.modules.values() for name in values}
        required = {'CallerMemory.prepare', 'CallerSource.block', 'CallerSource.exact_body',
                    'CallerSource.six_actions', 'CallerSource.six_groups',
                    'CallerOwnership.certificate', 'CallerOwnership.bounded_and_released',
                    'CallerServices.exact_reservations', 'CallerServices.admitted',
                    'CallerServices.all_axes', 'CallerServices.insufficient_decoders',
                    'CallerWitness.completed', 'CallerWitness.block', 'CallerWitness.memory',
                    'CallerAdmission.certificate', 'CallerAdmission.memory_bound',
                    'CallerAdmission.returned_released'}
        assert {'FormalRV.Examples.GE2021PreparationShared.' + name for name in required} <= names
        for module, filename in (('Input', 'input.sysprog'), ('RetainedInput', 'retained.sysprog'),
                                 ('RelocationInput', 'relocated.sysprog')):
            proofs.bind_text(f'FormalRV.Examples.GE2021PreparationShared.{module}.resource_source_text',
                             f'FormalRV/Examples/GE2021PreparationShared/{filename}')
        proofs.watched.update(ROOT / path for path in baseline['inputs_sha256'])
        proofs.watched.update([Path(__file__), baseline_path, catalog])
        before = proofs.snapshot()
        import_started = time.monotonic()
        clean = proofs.independent_import(ROOT / 'compiler/_scratch/resource-review/caller-import.lean')
        import_seconds = round(time.monotonic() - import_started, 3)
        print(f'PASS: {len(names)} declarations, {clean} clean checks, three source bindings', flush=True)
        print('Checking the complete two-call source with a fresh VM execution', flush=True)
        vm_started = time.monotonic()
        result = execute(parse_source(HERE / 'relocated.sysprog'))
        vm_seconds = round(time.monotonic() - vm_started, 3)
        assert tuple(result[k] for k in ('operations', 'peak_qubits', 'reserved_peak_qubits',
            'final_time_ns', 'reserved_until_ns')) == (333738, 1358, 1358, 22792727, 22792727)
        assert not result['missing_public_interfaces']
        assert result['lower_bound_evidence']['service_time_ns']['qubit_routing_bandwidth'] == 19487000
        assert before == proofs.snapshot(), 'inputs changed during Lean or VM checking'
        report.update(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
            source_linked_caller_ownership=True, all_caller_service_axes=True,
            canonical_source_admission=True, source_completion=True, exact_file_witness=True,
            scope='Exact parsed six-action caller and witness: canonical opaque ownership, '
                  'all service axes and source completion',
            upper_qubits=1358, source_deadline_ns=22792727,
            caller_actions=6, caller_service_reservations=6,
            returned_qubits_per_preparation=729, all_returned_qubits_released=True,
            checked_declarations=len(names), clean_checks=clean, proofs=proofs.modules,
            fresh_vm=compact(result), negative_controls=baseline['negative_controls'],
            negative_control_evidence='RELOCATION_VM_AUDIT.json; every recorded input hash checked',
            remaining='Compose physical execution, protocol and full-file obligations for this caller; '
                      'cPrepMasked surgery; arithmetic/factory families; whole GE2021 resource theorem.',
            inputs_sha256=before, elapsed_seconds=round(time.monotonic()-started, 3))
        report['stage_seconds'] = dict(independent_lean_import=import_seconds, fresh_vm=vm_seconds)
        print('PASS: caller ownership and all services; fresh VM: 1358 qubits, 22792727 ns', flush=True)
    except BaseException as error:
        report.update(status='FAIL', error=str(error))
        raise
    finally:
        output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reuse-audit', type=Path)
    main(parser.parse_args().reuse_audit)
