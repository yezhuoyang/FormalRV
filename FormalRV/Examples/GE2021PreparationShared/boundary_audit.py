"""Check the complete parametric preparation boundary and execute its two-call VM control.

The full GE2021 theorem and enclosing two-call Lean composition remain separate obligations.
Existing negative VM controls are reused only if every recorded input hash still matches.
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
    output = HERE / 'BOUNDARY_AUDIT.json'
    report = dict(status='RUNNING', full_GE2021_resource_theorem=False,
                  complete_parametric_opaque_call_certificate=False,
                  composed_two_call_lean_certificate=False)
    output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    try:
        baseline_path = HERE / 'RELOCATION_VM_AUDIT.json'
        baseline = json.loads(baseline_path.read_text(encoding='utf-8'))
        assert baseline['status'] == 'PASS' and len(baseline['negative_controls']) == 11
        for path, expected in baseline['inputs_sha256'].items():
            assert digest(ROOT / path) == expected, ('stale negative-control evidence', path)
        catalog = HERE / 'source_inputs.json'
        proofs = ProofInputs(ROOT, json.loads(catalog.read_text(encoding='utf-8')), reuse_audit)
        for filename in ('source_proofs.json', 'boundary_proofs.json'):
            manifest = HERE / filename
            for module, log in json.loads(manifest.read_text(encoding='utf-8')).items():
                proofs.checked(module, ROOT / log)
            proofs.watched.add(manifest)
        names = {name for values in proofs.modules.values() for name in values}
        required = {
            'RelocatedBlock.exact_ops', 'RelocatedBlock.exact_actions',
            'RelocatedActions.public_memory', 'RelocatedActions.routing', 'RelocatedActions.protocol',
            'RelocatedServices.reservations_eq', 'RelocatedServices.admitted',
            'RelocatedPublic.certificate', 'RelocatedCall.certificate',
            'RelocatedCall.one_opaque_action', 'RelocatedCall.one_service_reservation',
            'RelocatedCall.services', 'RelocatedCall.upper', 'RelocatedCall.large_coordinates',
            'RelocatedResources.source_resource_contract', 'RelocatedResources.every_schedule',
            'RelocatedResources.realized_bounds', 'RelocatedResources.authored_lower',
        }
        assert {'FormalRV.Examples.GE2021PreparationShared.' + n for n in required} <= names
        for module, filename in (('Input', 'input.sysprog'), ('RetainedInput', 'retained.sysprog'),
                                 ('RelocationInput', 'relocated.sysprog')):
            proofs.bind_text(f'FormalRV.Examples.GE2021PreparationShared.{module}.resource_source_text',
                             f'FormalRV/Examples/GE2021PreparationShared/{filename}')
        proofs.watched.update(ROOT / path for path in baseline['inputs_sha256'])
        proofs.watched.update([Path(__file__), baseline_path, catalog])
        before = proofs.snapshot()
        clean = proofs.independent_import(ROOT / 'compiler/_scratch/resource-review/boundary-import.lean')
        print(f'PASS: {len(names)} declarations, {clean} clean checks, three live source bindings', flush=True)
        result = execute(parse_source(HERE / 'relocated.sysprog'))
        assert tuple(result[k] for k in ('operations', 'peak_qubits', 'reserved_peak_qubits',
            'final_time_ns', 'reserved_until_ns')) == (333738, 1358, 1358, 22792727, 22792727)
        assert not result['missing_public_interfaces']
        assert result['lower_bound_evidence']['service_time_ns']['qubit_routing_bandwidth'] == 19487000
        calls = [call for call in result['calls'] if call['name'] == 'prepareYReturn']
        assert len(calls) == 2
        for call, abase, sbase, epoch in zip(calls, (17, 30000), (13, 40000), (7, 11396367)):
            assert (call['start_ns'], call['end_ns']) == (epoch, epoch + 11396320)
            assert call['returned_ancilla_qubits'] == 729
            interface = call['authored_interface']
            assert set(map(tuple, interface['returns'])) == {('ancilla', abase+i) for i in range(729)}
            assert set(map(tuple, interface['decodes'])) == {('syndrome', sbase+i) for i in range(19656)}
        assert before == proofs.snapshot(), 'inputs changed during Lean or VM checking'
        report.update(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
            complete_parametric_opaque_call_certificate=True,
            scope='Returning preparation at all natural qubit bases, record bases and entry epochs',
            public_interface_source='relocated.sysprog: spec prepareYReturn',
            elapsed_upper_ns=11396320, elapsed_lower_ns=9743500,
            upper_qubits=1358, returned_qubits=729,
            opaque_actions_per_caller=1, service_reservations_per_caller=1,
            checked_declarations=len(names), clean_checks=clean, proofs=proofs.modules,
            fresh_vm=compact(result),
            negative_controls=baseline['negative_controls'],
            negative_control_evidence='RELOCATION_VM_AUDIT.json; all recorded input hashes checked',
            remaining='Enclosing two-call Lean composition; cPrepMasked surgery; arithmetic/factory '
                      'families; complete GE2021 witness and whole-Shor resource composition.',
            inputs_sha256=before, elapsed_seconds=round(time.monotonic()-started, 3))
        print('PASS: complete parametric call boundary; fresh VM: 1358 qubits, 22792727 ns', flush=True)
    except BaseException as error:
        report.update(status='FAIL', error=str(error))
        raise
    finally:
        output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reuse-audit', type=Path)
    main(parser.parse_args().reuse_audit)
