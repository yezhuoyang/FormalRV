"""Independent, hashed audit of the compiler's public-frame protocol fixtures."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, expand, parse_source


def audit(directory=None, cases=None, indices=None, call_name='probe'):
    directory = directory or ROOT / 'FormalRV/Examples/PublicFrames'
    cases = cases or [('parallel', 2000, 4, [0, 0]), ('decoder_limited', 4000, 2, [0, 2000]),
                      ('slow_decoder', 2500, 4, [0, 0])]
    indices = indices or [0, 1, 10, 11]
    paths = [directory / f'{name}.sysprog' for name, *_ in cases]
    hashes = {p.relative_to(ROOT).as_posix(): hashlib.sha256(read_program_bytes(p)).hexdigest()
              for p in paths}
    observations = []
    for name, time, peak, starts in cases:
        source = parse_source(directory / f'{name}.sysprog')
        result = execute(source)
        assert result['final_time_ns'] == time
        assert result['peak_qubits'] == result['reserved_peak_qubits'] == peak
        assert sorted(c['start_ns'] for c in result['calls'] if c['name'] == call_name) == starts
        ops, _ = expand(source)
        for kind in ['request_ancilla', 'release_ancilla']:
            assert sorted(q for o in ops if o.kind == kind for q in o.qubits) == [
                ('ancilla', i) for i in indices]
        observations.append(dict(name=name, simulation=result))
    for p in paths:
        assert hashes[p.relative_to(ROOT).as_posix()] == hashlib.sha256(read_program_bytes(p)).hexdigest()
    return dict(scope='Actual public-frame/declaration/scheduler passes on physical gadget ASTs; '
                'not full QEC lowering or a universal OCaml refinement proof.',
                artifacts=hashes, cases=observations)


if __name__ == '__main__':
    result = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(result, encoding='utf-8')
    else:
        print(result, end='')
