"""Independent sparse quantum-branch audit of the actual EncoderPhase SysProg listings.

The resource VM checks the original schedules. This interpreter separately executes physical
gates, measurement branches, allocation resets, and partial traces on release. It does not
use the Lean tableau updates or infer a check circuit from the code's stabilizers.
"""
import hashlib
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, expand, parse_source
from ftq_vm.test_encoder_phase import CASES


def norm(v):
    return sum(abs(a) ** 2 for a in v.values())


def gate(v, name, wires):
    out = {}
    for bits, amplitude in v.items():
        q = wires[0]
        if name == 'H':
            terms = [(bits & ~(1 << q), amplitude / math.sqrt(2)),
                     (bits | (1 << q), (-1 if bits >> q & 1 else 1) *
                      amplitude / math.sqrt(2))]
        elif name in ('S', 'Sdg'):
            terms = [(bits, amplitude * ((1j if name == 'S' else -1j)
                      if bits >> q & 1 else 1))]
        elif name == 'X':
            terms = [(bits ^ (1 << q), amplitude)]
        elif name == 'CNOT':
            terms = [(bits ^ ((1 << wires[1]) if bits >> q & 1 else 0), amplitude)]
        else:
            raise AssertionError(f'Unsupported quantum gate {name}')
        for index, value in terms:
            out[index] = out.get(index, 0j) + value
    return {i: a for i, a in out.items() if abs(a) > 1e-14}


def split(v, q, discard):
    for bit in (0, 1):
        branch = {(i & ~(1 << q) if discard else i): a for i, a in v.items()
                  if (i >> q & 1) == bit}
        if norm(branch) > 1e-14:
            yield bit, branch


def expectation(v, paulis):
    image = {}
    for bits, amplitude in v.items():
        target, value = bits, amplitude
        for q, kind in paulis:
            bit = bits >> q & 1
            if kind in ('X', 'Y'):
                target ^= 1 << q
            if kind == 'Y':
                value *= -1j if bit else 1j
            elif kind == 'Z':
                value *= -1 if bit else 1
        image[target] = image.get(target, 0j) + value
    return sum(a.conjugate() * image.get(i, 0j) for i, a in v.items())


def quantum(ops):
    branches = [({0: 1 + 0j}, {})]
    before_maintenance = None
    releases = []
    for op in ops:
        assert all(reg == 'ancilla' for reg, _ in op.qubits)
        wires = [q for _, q in op.qubits]
        if op.kind == 'route':
            if set(wires) == {0, 1, 2}:
                before_maintenance = {
                    'stabilizer_ZZ': sum(expectation(v, [(0, 'Z'), (1, 'Z')]).real
                                         for v, _ in branches),
                    'logical_Y': sum(expectation(v, [(0, 'Y'), (1, 'X')]).real
                                     for v, _ in branches)}
        elif op.kind in ('H', 'S', 'Sdg', 'X', 'CNOT'):
            branches = [(gate(v, op.kind, wires), records) for v, records in branches]
        elif op.kind in ('request_ancilla', 'release_ancilla'):
            for q in wires:
                branches = [(part, dict(records)) for v, records in branches
                            for _, part in split(v, q, True)]
            if op.kind == 'release_ancilla':
                releases.extend(wires)
        elif op.kind == 'measure':
            assert op.arg == 'Z' and len(wires) == len(op.writes) == 1
            branches = [(part, {**records, op.writes[0]: bit}) for v, records in branches
                        for bit, part in split(v, wires[0], False)]
        elif op.kind == 'decode_syndrome':
            assert all(key in records for _, records in branches for key in op.reads)
        else:
            raise AssertionError(f'Unsupported instruction {op.kind}')
    assert before_maintenance is not None
    return dict(before_maintenance=before_maintenance,
                trace=sum(norm(v) for v, _ in branches),
                syndrome_one_probability=sum(norm(v) for v, r in branches
                                             if r.get(('syndrome', 0)) == 1),
                released=sorted(releases), branches=len(branches))


def audit():
    from dataclasses import replace
    cases, artifacts = [], {}
    for name, runtime in CASES:
        path = ROOT / 'FormalRV/Examples/EncoderPhase' / (name + '.sysprog')
        artifacts[path.relative_to(ROOT).as_posix()] = hashlib.sha256(read_program_bytes(path)).hexdigest()
        source = parse_source(path)
        resources = execute(source)
        assert resources['final_time_ns'] == runtime and resources['peak_qubits'] == 3
        ops, _ = expand(source)
        ops = sorted(ops, key=lambda o: (o.start, o.order))
        result = quantum(ops)
        assert abs(result['trace'] - 1) < 1e-12
        assert result['syndrome_one_probability'] == 0
        assert result['released'] == [0, 1, 2]
        assert all(abs(v - 1) < 1e-12 for v in result['before_maintenance'].values())
        wrong_phase = quantum([replace(o, kind='Sdg') if o.kind == 'S' else o for o in ops])
        assert abs(wrong_phase['before_maintenance']['logical_Y'] + 1) < 1e-12
        assert wrong_phase['syndrome_one_probability'] == 0  # Stabilizers alone miss this fault.
        omitted_check_gate = quantum([o for o in ops if not
            (o.kind == 'CNOT' and o.qubits == (('ancilla', 1), ('ancilla', 2)))])
        assert abs(omitted_check_gate['syndrome_one_probability'] - 0.5) < 1e-12
        check_reset = next(o for o in ops if o.kind == 'request_ancilla' and o.arg == 1)
        late = [o for o in ops if o is not check_reset]
        boundary = next(i for i, o in enumerate(late) if o.kind == 'route' and len(o.qubits) == 3)
        late.insert(boundary, check_reset)
        assert quantum(late) == result  # Quantum reorder only; timestamps are not re-admitted.
        cases.append(dict(name=name, runtime_ns=runtime, quantum=result,
                          wrong_phase=wrong_phase, missing_check_gate=omitted_check_gate,
                          disjoint_reset_reordering_equal=True))
    for path, digest in artifacts.items():
        assert hashlib.sha256(read_program_bytes(ROOT / path)).hexdigest() == digest
    return dict(scope='Numerical quantum branches of actual listings plus separate VM admission; '
                      'decoder computes no correction in this ideal zero-syndrome case. '
                      'All qubits are discarded at program end.', artifacts=artifacts, cases=cases)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
