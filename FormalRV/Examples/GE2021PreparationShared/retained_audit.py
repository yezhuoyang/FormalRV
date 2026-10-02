"""Source-bound Lean and independent VM audit of the returning preparation boundary.

By default this checks the storage/service boundary; --public also checks the
complete PublicGadgetContract. Neither is the full paper. Unchanged predecessor
proofs may be reused by their exact hashes.
"""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program
from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.system_resource_audit import ProofInputs
from retained_control import source


def main(reuse_audit, public=False):
    started = time.monotonic()
    report_path = HERE / ('PUBLIC_AUDIT.json' if public else 'RETAINED_AUDIT.json')
    report = {'status': 'RUNNING', 'started_at': datetime.now(timezone.utc).isoformat(),
              'full_GE2021_resource_theorem': False,
              'complete_public_gadget_contract': False}
    report_path.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    try:
        input_catalog = HERE / 'retained_inputs.json'
        inputs = json.loads(input_catalog.read_text(encoding='utf-8'))
        proofs = ProofInputs(ROOT, inputs, reuse_audit)
        manifest = HERE / 'retained_proofs.json'
        manifests = [manifest] + ([HERE / 'public_proofs.json'] if public else [])
        modules = {}
        for path in manifests:
            modules.update(json.loads(path.read_text(encoding='utf-8')))
        for module, log in modules.items():
            proofs.checked(module, ROOT / log)
        names = {name for items in proofs.modules.values() for name in items}
        required = {
            'FormalRV.Examples.GE2021PreparationShared.RetainedBoundary.resource_contract',
            'FormalRV.Examples.GE2021PreparationShared.RetainedBoundary.source',
            'FormalRV.Examples.GE2021PreparationShared.RetainedBoundary.machine_admission',
            'FormalRV.Examples.GE2021PreparationShared.RetainedBoundary.realized_lower',
            'FormalRV.Examples.GE2021PreparationShared.RetainedStorage.publicStorage',
            'FormalRV.Examples.GE2021PreparationShared.RetainedStorage.every_schedule',
            'FormalRV.Examples.GE2021PreparationShared.RetainedServices.admitted',
        }
        if public:
            required.update({
                'FormalRV.Examples.GE2021PreparationShared.RetainedPublic.certificate',
                'FormalRV.Examples.GE2021PreparationShared.RetainedPublic.one_opaque_action',
                'FormalRV.Examples.GE2021PreparationShared.RetainedPublic.one_service_reservation',
            })
        assert required <= names, f'missing proof roots: {required - names}'
        proofs.bind_text('FormalRV.Examples.GE2021PreparationShared.Input.resource_source_text',
                        'FormalRV/Examples/GE2021PreparationShared/input.sysprog')
        proofs.bind_text('FormalRV.Examples.GE2021PreparationShared.RetainedInput.resource_source_text',
                        'FormalRV/Examples/GE2021PreparationShared/retained.sysprog')
        proofs.watched.update([Path(__file__), HERE / 'retained_control.py', manifest, input_catalog,
                               ROOT / 'ftq_vm/sysprog.py', ROOT / 'ftq_vm/test_return_lower_bound.py',
                               ROOT / 'scripts/system_resource_build.py',
                               ROOT / 'scripts/test_system_resource_cache.py'])
        proofs.watched.update(manifests)
        text = read_program(HERE / 'retained.sysprog').replace('\r\n', '\n')
        assert text == source(), 'returning source differs from the exact prefix refactoring'
        before = proofs.snapshot()
        checks = proofs.independent_import(ROOT / 'compiler/_scratch/resource-review/retained-import.lean')
        print('PASS: fresh source-bound Lean import', flush=True)
        result = execute(parse_source(HERE / 'retained.sysprog'))
        assert tuple(result[k] for k in ('operations', 'peak_qubits', 'reserved_peak_qubits',
                     'final_time_ns', 'reserved_until_ns')) == (166869, 1358, 1358, 11396360, 11396360)
        assert not result['missing_public_interfaces']
        preparation = next(call for call in result['calls'] if call['name'] == 'prepareYReturn')
        assert preparation['returned_ancilla_qubits'] == 729
        report['vm'] = {k: result[k] for k in ('operations', 'peak_qubits', 'reserved_peak_qubits',
                        'final_time_ns', 'reserved_until_ns', 'service_peaks', 'lower_bound_evidence')}
        print('PASS: returning preparation and caller VM', flush=True)
        report['negative_controls'] = {}
        mutations = [
            ('early_use', '@11396320 ns  H  ancilla[0]', '@11396319 ns  H  ancilla[0]', 'CALL_OWNERSHIP'),
            ('missing_release', '  @11396360 ns  release_ancilla  count=729  ancilla[0:728]\n', '', 'ANCILLA_LEAK'),
            ('wrong_return_count', 'returned_ancilla_qubits: 729 total', 'returned_ancilla_qubits: 728 total', 'GADGET_RETURN'),
            ('ancilla_bandwidth', 'ancilla_bandwidth: 20 qubits/us', 'ancilla_bandwidth: 19 qubits/us', 'SERVICE_CAPACITY'),
        ]
        if public:
            mutations.extend([
                ('local_route', '  @36840 ns  route  ancilla[726:727]\n', '', 'ROUTE_REQUIRED'),
                ('record_interface', 'writes: syndrome[0:19655]; pending: none; decodes: syndrome[0:19655]',
                 'writes: syndrome[0:19654]; pending: none; decodes: syndrome[0:19654]', 'GADGET_INTERFACE'),
            ])
        with tempfile.TemporaryDirectory(prefix='ge2021_return_audit_') as directory:
            for name, old, new, expected in mutations:
                assert old in text
                path = Path(directory) / f'{name}.sysprog'
                path.write_text(text.replace(old, new, 1), encoding='utf-8')
                try:
                    execute(parse_source(path))
                except VMError as error:
                    assert error.info['code'] == expected, error.info
                    report['negative_controls'][name] = error.info
                    print(f'PASS: {name}: {expected}', flush=True)
                else:
                    raise AssertionError(f'{name} was incorrectly admitted')
        assert before == proofs.snapshot(), 'proof/source inputs changed during audit'
        report.update(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
            source_bound_returning_storage_contract=True, all_six_service_axes=True,
            ready_returned_qubits=729, upper_qubits=1358, upper_ns=11396320,
            scheduling_independent_lower_qubits=729, scheduling_independent_lower_ns=9743500,
            lower_scope='All admitted retimings/reorderings with the declared returned ports.',
            public_record_routing_contract_sealed=public,
            complete_public_gadget_contract=public,
            checked_declarations=sum(len(names) for names in proofs.modules.values()),
            clean_checks=checks, proofs=proofs.modules, inputs_sha256=before,
            elapsed_seconds=round(time.monotonic()-started, 3))
    except BaseException as error:
        report.update(status='FAIL', error=str(error))
        raise
    finally:
        report_path.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--reuse-audit', type=Path)
    parser.add_argument('--public', action='store_true', help='Also audit the complete public call certificate')
    args = parser.parse_args()
    main(args.reuse_audit, args.public)
