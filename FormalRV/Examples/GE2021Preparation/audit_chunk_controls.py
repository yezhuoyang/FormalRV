"""Hand-calculable bandwidth controls at the boundary of two Lean instruction chunks."""
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
DEST = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program
from ftq_vm.sysprog import VMError, execute, expand, parse_source, rates
from FormalRV.Examples.GE2021Preparation.audit_resource_bounds import digest


def source(overlap):
    machine = (DEST / 'input.machine').read_text(encoding='utf-8')
    machine = machine.replace('qubits: 20000000 total', 'qubits: 65 total')
    bandwidth = 6 if overlap else 3
    machine = machine.replace('ancilla_bandwidth: 20 qubits/us',
                              f'ancilla_bandwidth: {bandwidth} qubits/us')
    header = read_program(DEST / 'budget.sysprog').replace('\r\n', '\n').splitlines()[:2]
    lines = [*header, machine.strip(), 'spec program:',
             '  resource { qubits_min: 65 total, qubits: 65 total, '
             f'runtime_min: {78000 // bandwidth} ns, runtime: 26000 ns }}',
             'program[data: 0, ancilla: 65, c: 0, syndrome: 0]:']
    for index in range(65):
        start = 25400 if overlap and index == 64 else index * 400
        lines.append(f'  @{start} ns  request_ancilla  count=1  ancilla[{index}]')
    lines.append('  @26000 ns  release_ancilla  count=65  ancilla[0:64]')
    return '\n'.join(lines) + '\n'


def main():
    observations = {}
    for name, overlap, peak in [('chunk_linear', False, 3), ('chunk_overlap', True, 6)]:
        path = DEST / f'{name}.sysprog'
        expected = source(overlap)
        # Fixtures are explicit text inputs; an existing fixture must match its recipe.
        if not path.exists():
            path.write_text(expected, encoding='utf-8')
        assert read_program(path).replace('\r\n', '\n') == expected
        parsed = parse_source(path)
        result = execute(parsed)
        assert (result['operations'], result['peak_qubits'], result['final_time_ns']) == (
            66, 65, 26000)
        assert result['service_peaks']['ancilla_bandwidth'] == peak
        ops, calls = expand(parsed)
        assert not calls
        profiles = [[[op.start, op.start + op.duration, rates(op, {})['ancilla_bandwidth']]
                     for op in ops[start:start+64] if rates(op, {})['ancilla_bandwidth']]
                    for start in range(0, len(ops), 64)] + [[]]
        profile_path = DEST / f'{name}.profiles.json'
        profile_text = json.dumps(profiles) + '\n'
        if not profile_path.exists():
            profile_path.write_text(profile_text, encoding='utf-8')
        assert profile_path.read_text(encoding='utf-8') == profile_text
        observations[name] = dict(operations=66, peak_qubits=65, completion_ns=26000,
                                  ancilla_peak_qubits_per_us=peak, sha256=digest(path),
                                  profile_sha256=digest(profile_path))
    with tempfile.TemporaryDirectory(prefix='ge2021_chunk_boundary_') as folder:
        wrong = Path(folder) / 'insufficient.sysprog'
        wrong.write_text(source(True).replace('ancilla_bandwidth: 6 qubits/us',
                                               'ancilla_bandwidth: 5 qubits/us'), encoding='utf-8')
        try:
            execute(parse_source(wrong))
        except VMError as error:
            assert error.info['code'] == 'SERVICE_CAPACITY', error.info
            rejection = error.info
        else:
            raise AssertionError('VM lost the live reservation across the 64-op boundary')
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
                  observations=observations, insufficient_capacity_rejected=rejection,
                  driver_sha256=digest(Path(__file__)),
                  vm_sha256=digest(ROOT / 'ftq_vm/sysprog.py'),
                  scope='Independent VM audit of explicit 66-op inputs; Lean checks are separate.')
    (DEST / 'CHUNK_VM_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('PASS: two 66-op text programs; peaks 3 and 6 qubits/us; cross-chunk overload rejected.')


if __name__ == '__main__':
    main()
