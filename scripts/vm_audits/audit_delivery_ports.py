"""Hash the actual compiled batch artifacts and audit full independent VM execution."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, expand, parse_source
from ftq_vm.test_delivery_ports import CASES


def audit():
    hashes, cases = {}, []
    directory = ROOT / 'FormalRV/Examples/DeliveryPorts'
    for name, time, peak, width in CASES:
        for extension in ['.qec', '.sysprog']:
            path = directory / (name + extension)
            hashes[path.relative_to(ROOT).as_posix()] = hashlib.sha256(read_program_bytes(path)).hexdigest()
        source = parse_source(directory / (name + '.sysprog'))
        result = execute(source)
        ops, _ = expand(source)
        draws = [op for op in ops if op.kind == 'request_magic']
        assert result['final_time_ns'] == time
        assert result['peak_qubits'] == result['reserved_peak_qubits'] == peak
        assert len(draws) == 2
        assert [op.qubits for op in draws] == [
            tuple(('ancilla', q) for q in range(j*width, (j+1)*width)) for j in range(2)]
        for draw in draws:
            assert any(op.kind == 'release_ancilla' and op.qubits == draw.work and
                       op.start >= draw.start + draw.duration for op in ops)
        cases.append(dict(name=name, simulation=result,
                          deliveries=[dict(start_ns=op.start, duration_ns=op.duration,
                                           outputs=op.qubits, workspace=op.work) for op in draws]))
    for relative, digest in hashes.items():
        assert hashlib.sha256(read_program_bytes(ROOT / relative)).hexdigest() == digest
    return dict(scope='Source-bound typed delivery ports and full resource execution. Encoded '
                      'factory state correctness is a separate quantum implementation contract.',
                artifacts=hashes, cases=cases)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
