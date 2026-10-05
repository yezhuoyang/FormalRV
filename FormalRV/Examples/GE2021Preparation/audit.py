"""Recompile paper preparation on its fixed baseline and independently audit the actual text."""
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
DEST = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program, read_program_bytes
from ftq_vm.sysprog import VMError, execute, expand, parse_source


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


# A different representation and direction from the compiler's backwards signed-row check:
# evolve the entire initial stabilizer basis forwards, then solve subgroup membership.
# Represent i^phase X^x Z^z with Python integer bitsets. No statevector is allocated.
def product(left, right):
    x, z, p = left
    a, b, q = right
    return x ^ a, z ^ b, (p + q + 2 * (z & a).bit_count()) % 4


def pauli(text):
    text = re.sub(r'^\s*(?:stab|log[ZX]\[\d+\])\s+', '', text)
    x = z = p = 0
    if text.strip().startswith('-'):
        p = 2
    for axis, index in re.findall(r'([XYZ])\[(\d+)\]', text):
        bit = 1 << int(index)
        assert not ((x | z) & bit), 'duplicate Pauli address'
        x |= bit if axis in 'XY' else 0
        z |= bit if axis in 'YZ' else 0
        p += axis == 'Y'
    return x, z, p % 4


def encoder_accepts(width, gates, requested):
    rows = [(0, 1 << q, 0) for q in range(width)]
    for kind, qubits in gates:
        c = qubits[0]
        assert 0 <= c < width
        updated = []
        for x, z, p in rows:
            xc, zc = (x >> c) & 1, (z >> c) & 1
            if kind == 'H':
                p += 2 * xc * zc
                x ^= (xc ^ zc) << c
                z ^= (xc ^ zc) << c
            elif kind in ('S', 'Sdg'):
                p += xc if kind == 'S' else -xc
                z ^= xc << c
            elif kind == 'X':
                p += 2 * zc
            elif kind == 'CNOT':
                t = qubits[1]
                assert 0 <= t < width and t != c
                x ^= xc << t
                z ^= ((z >> t) & 1) << c
            else:
                raise AssertionError(kind)
            updated.append((x, z, p % 4))
        rows = updated
    basis = {}
    for row in rows:
        while (key := row[0] | (row[1] << width)):
            pivot = key.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row = product(row, basis[pivot])
        else:
            assert row[2] == 0, 'inconsistent stabilizer state'
    assert len(basis) == width
    for row in requested:
        while (key := row[0] | (row[1] << width)):
            pivot = key.bit_length() - 1
            if pivot not in basis:
                return False
            row = product(row, basis[pivot])
        if row[2]:
            return False
    return True


def quantum_audit(ops):
    code_text = read_program(DEST / 'input.qec').replace('\r\n', '\n')
    checks = [pauli(line) for line in code_text.splitlines() if line.strip().startswith('stab ')]
    lx = pauli(next(line for line in code_text.splitlines() if line.strip().startswith('logX[0]')))
    lz = pauli(next(line for line in code_text.splitlines() if line.strip().startswith('logZ[0]')))
    x, z, p = product(lx, lz)
    requested = checks + [(x, z, (p + 1) % 4)]
    gates = [(op.kind, tuple(q for _, q in op.qubits)) for op in ops
             if op.kind in ('H', 'S', 'Sdg', 'X', 'CNOT')
             and op.qubits and all(reg == 'ancilla' and q < 729 for reg, q in op.qubits)]
    assert len(checks) == 728 and len(gates) == 1432
    assert encoder_accepts(729, gates, requested)
    assert not encoder_accepts(729, [g for g in gates if g[0] != 'S'], requested)
    assert not encoder_accepts(729, [('Sdg' if k == 'S' else k, q) for k, q in gates], requested)
    return dict(physical_qubits=729, checks=728, logical_y_checks=1, encoder_gates=len(gates),
                method='Forward stabilizer evolution and signed subgroup membership',
                missing_phase_rejected=True, conjugated_phase_rejected=True,
                scope='Encoder projection only; maintenance instruments and faults need separate proofs.')


def main():
    watched = [Path(__file__), *DEST.glob('*.qec'), *DEST.glob('*.machine'),
               *DEST.glob('*.sysspec'), *DEST.glob('*.sysprog'), *DEST.glob('*.lean'),
               * (ROOT / 'compiler/lib').rglob('*.ml'), ROOT / 'compiler/bin/qec_sys.ml',
               ROOT / 'ftq_vm/sysprog.py']
    before = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    baseline = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/GE2021Surface27/input.machine'
    assert (DEST / 'input.machine').read_bytes() == baseline.read_bytes(), 'baseline changed'
    env = dict(os.environ)
    switch = Path('C:/Users/yezhu/AppData/Local/opam/4.14.1')
    env['PATH'] = str(switch / 'bin') + os.pathsep + env['PATH']
    env['OPAM_SWITCH_PREFIX'] = str(switch)
    env['CAML_LD_LIBRARY_PATH'] = ';'.join(str(switch / part) for part in
                                        ('lib/stublibs', 'lib/ocaml/stublibs', 'lib/ocaml'))
    results = {}
    with tempfile.TemporaryDirectory(prefix='ge2021_preparation_') as folder:
        for name, expected in [('input', (166868, 1457, 9813580)), ('budget', (9, 1, 1320))]:
            out = Path(folder) / (name + '.sysprog')
            started = time.monotonic()
            compiled = subprocess.run(['dune', 'exec', '--build-dir', '_build_guard_schedule',
                                       './bin/qec_sys.exe', '--', str(DEST / (name + '.qec')),
                                       '--machine', str(DEST / 'input.machine'), '--system-spec',
                                       str(DEST / (name + '.sysspec')), '-o', str(out)],
                                      cwd=ROOT / 'compiler', env=env, capture_output=True,
                                      encoding='utf-8', timeout=120)
            assert compiled.returncode == 0, compiled.stdout + compiled.stderr
            elapsed = time.monotonic() - started
            assert out.read_bytes() == read_program_bytes(DEST / out.name), name
            source = parse_source(out)
            result = execute(source)
            assert tuple(result[key] for key in ('operations', 'peak_qubits', 'final_time_ns')) == expected
            assert result['machine']['qubits'] == 20000000
            results[name] = dict(compile_wall_seconds=elapsed,
                                 **{key: result[key] for key in ('operations', 'peak_qubits',
                                    'final_time_ns', 'service_peaks', 'lower_bound_evidence')})
            if name == 'input':
                ops, calls = expand(source)
                assert not calls
                results[name]['encoder_audit'] = quantum_audit(ops)
                counts = Counter(op.kind for op in ops)
                assert counts['decode_syndrome'] == 9 and counts['measure'] == 19656
                # Surface-27: 52 boundary checks of weight 2, 676 bulk checks of weight 4.
                # One corridor also contains its check ancilla; encoder routes use 2 qubits.
                routing_work = (27 * (52 * 2 + 676 * 4) + 1066 * 2) * 1500
                assert routing_work == 116922000 and routing_work // 12 == 9743500
                results[name]['hand_routing_work'] = routing_work
                text = out.read_text(encoding='utf-8')
                route = next(op for op in ops if op.kind == 'route')
                lines = text.splitlines()
                assert ' route ' in lines[route.line - 1]
                missing_route = '\n'.join(lines[:route.line - 1] + lines[route.line:]) + '\n'
                for label, altered in [
                    ('missing_route', missing_route),
                    ('missing_decoders', '\n'.join(line for line in lines if ' decode_syndrome ' not in line)),
                    ('tight_program_budget', text.replace('qubits: 1457 total', 'qubits: 1456 total'))]:
                    negative = Path(folder) / (label + '.sysprog')
                    negative.write_text(altered, encoding='utf-8')
                    try:
                        execute(parse_source(negative))
                    except VMError as error:
                        results.setdefault('rejections', {})[label] = error.info
                    else:
                        raise AssertionError('invalid variant admitted: ' + label)
    assert before == {str(path.relative_to(ROOT)): digest(path) for path in watched}, 'inputs changed'
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
                  fixed_machine_sha256=digest(baseline), source_sha256=before, results=results,
                  large_lean_resource_certificate=False, complete_paper_resource_theorems=0)
    (DEST / 'VM_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('PASS: 166868-instruction preparation, 729 encoder observables, 3 VM rejection controls, '
          'and one-qubit budget regression; machine baseline unchanged.')


if __name__ == '__main__':
    main()
