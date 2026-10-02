"""Independent resource-only audit of the full preparation schedule and its work totals."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
DEST = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program, read_program_bytes
from ftq_vm.sysprog import VMError, execute, expand, parse_source, rates


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def main():
    original = DEST / 'input.sysprog'
    baseline = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/GE2021Surface27/input.machine'
    watched = [original, DEST / 'input.machine', baseline, Path(__file__),
               ROOT / 'ftq_vm/sysprog.py', ROOT / 'ftq_vm/ownership.py']
    hashes = {str(p.relative_to(ROOT)): digest(p) for p in watched}
    assert (DEST / 'input.machine').read_bytes() == baseline.read_bytes()
    source = parse_source(original)
    result = execute(source)
    assert (result['operations'], result['peak_qubits'], result['final_time_ns']) == (
        166868, 1457, 9813580)
    ops, calls = expand(source)
    assert not calls
    work = {key: sum(rates(op, {})[key] * op.duration for op in ops)
            for key in rates(ops[0], {})}
    assert work == dict(factories=0, max_parallel_gates=6558320, decoders=108000,
                       classical_data_bandwidth=47174400, qubit_routing_bandwidth=116922000,
                       ancilla_bandwidth=24316400), work
    # This work calculation ignores selected start times. Its capacity floor is evidence
    # about every admitted schedule of this workload, not the observed completion time.
    routing_floor = (work['qubit_routing_bandwidth'] +
                     source.machine['qubit_routing_bandwidth'] - 1) // (
                         source.machine['qubit_routing_bandwidth'])
    assert routing_floor == source.specs['program']['runtime_min'] == 9743500
    assert source.specs['program']['qubits_min'] == 729
    lower = result['lower_bound_evidence']
    assert 729 <= lower['qubits'] <= result['peak_qubits']
    assert routing_floor <= lower['time_ns'] <= result['final_time_ns']
    controls = {}
    text = read_program(original).replace('\r\n', '\n')
    with tempfile.TemporaryDirectory(prefix='ge2021_resource_controls_') as folder:
        # Every active service is constrained independently. No change is made to the
        # stored machine or schedule. This preparation has no factory jobs.
        for key, old, new in [
            ('qubits', '20000000 total', '1456 total'),
            ('max_parallel_gates', '96 total', '9 total'),
            ('decoders', '12 total', '0 total'),
            ('classical_data_bandwidth', '192 bits/us', '191 bits/us'),
            ('qubit_routing_bandwidth', '12 qubits/us', '11 qubits/us'),
            ('ancilla_bandwidth', '20 qubits/us', '19 qubits/us'),
        ]:
            old_field, new_field = f'{key}: {old}', f'{key}: {new}'
            assert old_field in text
            path = Path(folder) / f'{key}.sysprog'
            path.write_text(text.replace(old_field, new_field, 1), encoding='utf-8')
            try:
                execute(parse_source(path))
            except VMError as error:
                assert error.info['code'] in ('SERVICE_CAPACITY', 'QUBIT_CAPACITY'), error.info
                controls[key] = error.info
            else:
                raise AssertionError(f'VM accepted insufficient {key}')
    assert hashes == {str(p.relative_to(ROOT)): digest(p) for p in watched}
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
                  source_sha256=hashes, service_work=work,
                  observation={key: result[key] for key in (
                      'operations', 'peak_qubits', 'final_time_ns', 'service_peaks')},
                  authored_program_spec=source.specs['program'],
                  routing_work_time_floor_ns=routing_floor, lower_bound_evidence=lower,
                  rejected_controls=controls, machine_baseline_unchanged=True,
                  scope='Resource simulation and work audit; Lean admission is separate.')
    (DEST / 'RESOURCE_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('PASS: full preparation resource simulation; exact work on all six axes; '
          'six insufficient-capacity controls rejected; baseline unchanged.')


if __name__ == '__main__':
    main()
