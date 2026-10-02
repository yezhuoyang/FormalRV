"""Audit register/clock contract transport and a two-call preparation control.

The source transformation is checked in Lean, as are the relocated implementation
contracts. Universal expansion of the parametric wrapper and the entire GE2021
program are deliberately reported as separate, still-open obligations.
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
from relocation_control import source


def compact(result):
    return {key: result[key] for key in ('operations', 'peak_qubits',
        'reserved_peak_qubits', 'final_time_ns', 'reserved_until_ns',
        'service_peaks', 'reserved_service_peaks', 'lower_bound_evidence')}


def main(reuse_audit, vm_only=False):
    started = time.monotonic()
    output = HERE / ('RELOCATION_VM_AUDIT.json' if vm_only else 'RELOCATION_AUDIT.json')
    report = {'status': 'RUNNING', 'started_at': datetime.now(timezone.utc).isoformat(),
        'full_GE2021_resource_theorem': False,
        'parametric_wrapper_expansion_proved': False,
        'relocated_implementation_contract_proved': False}
    output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    try:
        manifest, catalog = HERE / 'relocation_proofs.json', HERE / 'relocation_inputs.json'
        proofs = ProofInputs(ROOT, json.loads(catalog.read_text(encoding='utf-8')), reuse_audit)
        if not vm_only:
            for module, log in json.loads(manifest.read_text(encoding='utf-8')).items():
                proofs.checked(module, ROOT / log)
            names = {name for items in proofs.modules.values() for name in items}
            prefix = 'FormalRV.Examples.GE2021PreparationShared.RetainedRelocation.'
            required = {prefix + name for name in ('memory', 'protocol', 'routing',
                'ssa', 'machine_admission', 'every_schedule', 'realized_bounds')}
            required.add('FormalRV.Examples.GE2021PreparationShared.RelocationInput.exact_body')
            required.add('FormalRV.Examples.GE2021PreparationShared.RelocationInput.public_interface')
            assert required <= names, f'missing proof roots: {required - names}'
            for module, filename in (('Input', 'input.sysprog'),
                                     ('RetainedInput', 'retained.sysprog'),
                                     ('RelocationInput', 'relocated.sysprog')):
                proofs.bind_text(f'FormalRV.Examples.GE2021PreparationShared.{module}.resource_source_text',
                                 f'FormalRV/Examples/GE2021PreparationShared/{filename}')
        proofs.watched.update([Path(__file__), HERE / 'relocation_control.py',
            HERE / 'retained_control.py', HERE / 'input.sysprog', HERE / 'retained.sysprog',
            HERE / 'relocated.sysprog', manifest, catalog, ROOT / 'ftq_vm/sysprog.py',
            ROOT / 'ftq_vm/ownership.py', ROOT / 'ftq_vm/public_interface.py',
            ROOT / 'scripts/system_resource_build.py'])
        before = proofs.snapshot()
        if not vm_only:
            report['clean_checks'] = proofs.independent_import(
                ROOT / 'compiler/_scratch/resource-review/relocation-import.lean')
            print('PASS: independent Lean import and live source bindings', flush=True)
        text = read_program(HERE / 'relocated.sysprog').replace('\r\n', '\n')
        assert text == source()
        result = execute(parse_source(HERE / 'relocated.sysprog'))
        assert tuple(result[k] for k in ('operations', 'peak_qubits', 'reserved_peak_qubits',
            'final_time_ns', 'reserved_until_ns')) == (333738, 1358, 1358, 22792727, 22792727)
        assert not result['missing_public_interfaces']
        assert result['lower_bound_evidence']['service_time_ns']['qubit_routing_bandwidth'] == 19487000
        calls = [call for call in result['calls'] if call['name'] == 'prepareYReturn']
        assert len(calls) == 2
        for call, abase, sbase, epoch in zip(calls, (17, 30000), (13, 40000), (7, 11396367)):
            assert call['start_ns'] == epoch and call['end_ns'] == epoch + 11396320
            assert call['returned_ancilla_qubits'] == 729
            interface = call['authored_interface']
            assert set(map(tuple, interface['returns'])) == {('ancilla', abase+i) for i in range(729)}
            assert set(map(tuple, interface['decodes'])) == {('syndrome', sbase+i) for i in range(19656)}
        report['vm'] = compact(result)
        print('PASS: two fresh calls, 1358 qubits, 22792727 ns', flush=True)
        report['negative_controls'] = {}
        mutations = [
            ('reused_quantum_names', 'call prepareYReturn(30000, 40000)',
                'call prepareYReturn(17, 40000)', 'SSA_REALLOCATION'),
            ('reused_syndrome_names', 'call prepareYReturn(30000, 40000)',
                'call prepareYReturn(30000, 13)', 'RECORD_OVERWRITE'),
            ('early_use', '@11396327 ns  H', '@11396326 ns  H', 'CALL_OWNERSHIP'),
            ('early_release', '@11396367 ns  release_ancilla',
                '@11396326 ns  release_ancilla', 'DEPENDENCY_ORDER'),
            ('ancilla_bandwidth', 'ancilla_bandwidth: 20 qubits/us',
                'ancilla_bandwidth: 19 qubits/us', 'SERVICE_CAPACITY'),
            ('routing_bandwidth', 'qubit_routing_bandwidth: 12 qubits/us',
                'qubit_routing_bandwidth: 11 qubits/us', 'SERVICE_CAPACITY'),
            ('classical_bandwidth', 'classical_data_bandwidth: 192 bits/us',
                'classical_data_bandwidth: 181 bits/us', 'SERVICE_CAPACITY'),
            ('decoder_reservation', 'decoders: 12 total', 'decoders: 11 total', 'CALL_SERVICE_CAPACITY'),
            ('gate_reservation', 'max_parallel_gates: 96 total',
                'max_parallel_gates: 95 total', 'CALL_SERVICE_CAPACITY'),
            ('qubit_capacity', 'qubits: 20000000 total', 'qubits: 1357 total', 'QUBIT_CAPACITY'),
            ('unreleased_return', '@22792727 ns  release_ancilla  count=729  ancilla[30000:30728]',
                '@22792727 ns  release_ancilla  count=728  ancilla[30000:30727]', 'ANCILLA_LEAK'),
        ]
        with tempfile.TemporaryDirectory(prefix='ge2021_relocation_audit_') as directory:
            for name, old, new, expected in mutations:
                assert old in text
                path = Path(directory) / f'{name}.sysprog'
                path.write_text(text.replace(old, new, 1), encoding='utf-8')
                try:
                    execute(parse_source(path))
                except VMError as error:
                    assert error.info['code'] == expected, (name, error.info)
                    report['negative_controls'][name] = error.info
                    print(f'PASS: {name}: {expected}', flush=True)
                else:
                    raise AssertionError(f'{name} was incorrectly admitted')
        assert before == proofs.snapshot(), 'proof/source inputs changed during audit'
        report.update(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
            relocated_implementation_contract_proved=not vm_only,
            elapsed_upper_ns=11396320, elapsed_lower_ns=9743500,
            upper_qubits=1358, returned_qubits=729,
            remaining='Universal source expansion and opaque call assembly for the parametric wrapper; cPrepMasked surgery, arithmetic/factory contracts and whole-Shor composition.',
            checked_declarations=sum(len(names) for names in proofs.modules.values()),
            proofs=proofs.modules, inputs_sha256=before,
            elapsed_seconds=round(time.monotonic()-started, 3))
    except BaseException as error:
        report.update(status='FAIL', error=str(error))
        raise
    finally:
        output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reuse-audit', type=Path)
    parser.add_argument('--vm-only', action='store_true')
    args = parser.parse_args()
    main(args.reuse_audit, args.vm_only)
