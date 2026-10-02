"""Audit universal source-linked preparation proofs and an independent capacity control.

This does not certify the enclosing two-call program in Lean or the full paper.
Baseline VM evidence is reused only after checking every frozen input hash.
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
from scripts.program_sources import read_program
from scripts.system_resource_audit import ProofInputs, digest
from ftq_vm.sysprog import execute, parse_source
from relocation_audit import compact


def capacity_control():
    text = read_program(HERE / 'relocated.sysprog').replace('\r\n', '\n')
    # The complete changed machine and both lower claims remain human-readable.
    changes = (
        ('# schedule d=27 react=12000 factories=28', '# schedule d=27 react=12000 factories=0'),
        ('qubits: 20000000 total', 'qubits: 1358 total'),
        ('factories: 28 total', 'factories: 0 total'),
        ('qubit_routing_bandwidth: 12 qubits/us', 'qubit_routing_bandwidth: 24 qubits/us'),
        ('runtime_min: 9743500 ns', 'runtime_min: 4871750 ns'),
        ('runtime_min: 19487000 ns', 'runtime_min: 9743500 ns'),
    )
    for old, new in changes:
        assert old in text, ('missing control input', old)
        text = text.replace(old, new, 1)
    path = ROOT / 'compiler/_scratch/resource-review/relocated-capacity-control.sysprog'
    path.write_text(text, encoding='utf-8')
    return path, dict(changes)


def main(reuse_audit):
    started = time.monotonic()
    output = HERE / 'SOURCE_AUDIT.json'
    report = dict(status='RUNNING', full_GE2021_resource_theorem=False,
        complete_parametric_opaque_call_certificate=False, composed_two_call_lean_certificate=False)
    output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    try:
        vm_path = HERE / 'RELOCATION_VM_AUDIT.json'
        vm = json.loads(vm_path.read_text(encoding='utf-8'))
        assert vm['status'] == 'PASS' and len(vm['negative_controls']) == 11
        for path, expected in vm['inputs_sha256'].items():
            assert digest(ROOT / path) == expected, ('stale baseline VM audit', path)
        manifest, catalog = HERE / 'source_proofs.json', HERE / 'source_inputs.json'
        proofs = ProofInputs(ROOT, json.loads(catalog.read_text(encoding='utf-8')), reuse_audit)
        for module, log in json.loads(manifest.read_text(encoding='utf-8')).items():
            proofs.checked(module, ROOT / log)
        names = {name for values in proofs.modules.values() for name in values}
        required = {
            'RelocatedSource.source', 'RelocatedOperations.normalized_epoch',
            'RelocatedOperations.source', 'RelocatedResources.source_resource_contract',
            'RelocatedResources.authored_protocol', 'RelocatedResources.authored_lower',
            'RelocatedResources.every_schedule', 'RelocatedResources.realized_bounds',
            'RelocatedResources.machine_admission', 'RelocatedResources.routing_capacity_floor',
            'RelocatedReuse.large_coordinates', 'RelocatedReuse.compact_machine',
            'RelocatedReuse.faster_machine', 'RelocatedReuse.faster_floor',
        }
        assert {'FormalRV.Examples.GE2021PreparationShared.' + name for name in required} <= names
        for module, filename in (('Input', 'input.sysprog'), ('RetainedInput', 'retained.sysprog'),
                                 ('RelocationInput', 'relocated.sysprog')):
            proofs.bind_text(f'FormalRV.Examples.GE2021PreparationShared.{module}.resource_source_text',
                             f'FormalRV/Examples/GE2021PreparationShared/{filename}')
        control, changes = capacity_control()
        proofs.watched.update(ROOT / path for path in vm['inputs_sha256'])
        proofs.watched.update([Path(__file__), vm_path, manifest, catalog, control])
        before = proofs.snapshot()
        clean = proofs.independent_import(ROOT / 'compiler/_scratch/resource-review/source-import.lean')
        print(f'PASS: {len(names)} declarations, {clean} clean checks, three live text bindings', flush=True)
        result = execute(parse_source(control))
        assert tuple(result[k] for k in ('operations', 'peak_qubits', 'reserved_peak_qubits',
            'final_time_ns', 'reserved_until_ns')) == (333738, 1358, 1358, 22792727, 22792727)
        assert not result['missing_public_interfaces']
        assert result['lower_bound_evidence']['service_time_ns']['qubit_routing_bandwidth'] == 9743500
        assert before == proofs.snapshot(), 'audit inputs changed during kernel or VM checking'
        report.update(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
            parametric_wrapper_expansion_proved=True, source_linked_resource_bounds_proved=True,
            elapsed_upper_ns=11396320, elapsed_lower_ns=9743500,
            upper_qubits=1358, returned_qubits=729,
            checked_declarations=len(names), clean_checks=clean, proofs=proofs.modules,
            baseline_vm=vm['vm'], negative_controls=vm['negative_controls'],
            baseline_vm_audit='RELOCATION_VM_AUDIT.json; all input hashes verified',
            capacity_control=dict(source=str(control.relative_to(ROOT)), changes=changes, vm=compact(result)),
            remaining='Opaque parent-call assembly for the parameterized wrapper; cPrepMasked surgery, arithmetic/factory contracts and whole-Shor composition.',
            inputs_sha256=before, elapsed_seconds=round(time.monotonic()-started, 3))
        print('PASS: capacity control, 1358 qubits, zero factories, routing 24 qubits/us; '
              'same upper witness, halved routing-work lower floor', flush=True)
    except BaseException as error:
        report.update(status='FAIL', error=str(error))
        raise
    finally:
        output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reuse-audit', type=Path)
    main(parser.parse_args().reuse_audit)
