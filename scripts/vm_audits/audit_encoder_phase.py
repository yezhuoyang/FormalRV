"""Independent resource audit of four actual encoded preparation listings."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, expand, parse_source
from ftq_vm.test_encoder_phase import CASES


def audit():
    hashes, cases = {}, []
    directory = ROOT / 'FormalRV/Examples/EncoderPhase'
    for name, time in CASES:
        for suffix in ['.qec', '.machine', '.sysprog']:
            path = directory / (name + suffix)
            hashes[path.relative_to(ROOT).as_posix()] = hashlib.sha256(read_program_bytes(path)).hexdigest()
        source = parse_source(directory / (name + '.sysprog'))
        result = execute(source)
        ops, _ = expand(source)
        assert result['final_time_ns'] == time
        assert result['peak_qubits'] == result['reserved_peak_qubits'] == 3
        assert sorted(q for op in ops if op.kind == 'release_ancilla' for q in op.qubits) == [
            ('ancilla', 0), ('ancilla', 1), ('ancilla', 2)]
        cases.append(dict(name=name, simulation=result, schedule=[
            dict(kind=op.kind, start_ns=op.start, duration_ns=op.duration, qubits=op.qubits)
            for op in ops]))
    for name, digest in hashes.items():
        assert hashlib.sha256(read_program_bytes(ROOT / name)).hexdigest() == digest
    return dict(scope='Independent full resource execution, including check extraction, decoding '
                      'and explicit returns. Quantum prefix correctness is a separate Lean proof; '
                      'this VM does not simulate amplitudes.', artifacts=hashes, cases=cases)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
