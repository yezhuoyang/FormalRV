"""Explicit, independently checked Clifford+T feedback rotations for GE2021.

The optional pygridsynth dependency generates candidates only. The saved strings
are checked by a separate high precision matrix multiplication, in emitted order.
No synthesis cost or accuracy is accepted just because the generator reports it.
"""
from __future__ import annotations
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
import mpmath as mp

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = ROOT / 'FormalRV/Audit/GidneyEkera2021/Resource/Reports/ROTATION_SEQUENCES.json'
CUTOFF = 28
EPSILON = '1e-11'


def matrix(sequence):
    gates = {
        'H': mp.matrix([[1, 1], [1, -1]]) / mp.sqrt(2),
        'T': mp.diag([1, mp.exp(1j*mp.pi/4)]),
        'S': mp.diag([1, 1j]),
        'X': mp.matrix([[0, 1], [1, 0]]),
        'W': mp.eye(2)*mp.exp(1j*mp.pi/4),
    }
    value = mp.eye(2)
    for gate in reversed(sequence):
        value = gates[gate] * value
    return value


def check(sequence, gap):
    with mp.workdps(90):
        theta = -mp.pi / mp.mpf(2)**(gap+1)
        target = mp.diag([mp.exp(-1j*theta/2), mp.exp(1j*theta/2)])
        # Frobenius norm bounds the operator norm. Retain global phase for the
        # independent synthesis check, even though circuit emission drops W.
        error = mp.norm(matrix(sequence) - target)
        if error > mp.mpf(EPSILON)*mp.sqrt(2):
            raise ValueError(f'Incorrect synthesis or gate order for gap {gap}: {error}')
        return mp.nstr(error, 30)


def generate():
    sys.path.insert(0, str(ROOT / 'compiler/_scratch/ge_synthesis_deps'))
    from pygridsynth.gridsynth import gridsynth_gates
    import importlib.metadata
    rows = []
    for gap in range(2, CUTOFF+1):
        with mp.workdps(90):
            sequence = gridsynth_gates(theta=-mp.pi/mp.mpf(2)**(gap+1),
                                      epsilon=mp.mpf(EPSILON), dps=90, seed=gap)
        rows.append(dict(gap=gap, product_order=sequence,
                         frobenius_error=check(sequence, gap), counts=dict(Counter(sequence))))
        print(f'gap {gap}: {len(sequence)} gates; independent check passed', flush=True)
        MANIFEST.write_text(json.dumps(dict(generator='pygridsynth', version=importlib.metadata.version('pygridsynth'),
            source='https://github.com/quantum-programming/pygridsynth', epsilon=EPSILON,
            cutoff=CUTOFF, rows=rows), indent=2)+'\n', encoding='utf-8')


def sources():
    saved = json.loads(MANIFEST.read_text(encoding='utf-8'))
    if saved['cutoff'] != CUTOFF or saved['epsilon'] != EPSILON or [r['gap'] for r in saved['rows']] != list(range(2,CUTOFF+1)):
        raise ValueError('Incomplete synthesis manifest')
    # The source convention is Rz(q,k)=diag(1, exp(-i*pi/2^k)).
    bodies = {'H':'H(q)', 'X':'X(q)', 'T':'Z(q)\n  Rz(q, 1)\n  Rz(q, 2)',
              'Td':'Rz(q, 2)', 'S':'Z(q)\n  Rz(q, 1)', 'Sd':'Rz(q, 1)'}
    out = []
    for gate, body in bodies.items():
        out.append(f'gadget geSynth{gate}[q: q + 1](q):\n  {body}\n\nspec geSynth{gate}:\n  requires q < dim\n  resource {{ qubits: 1 }}\n')
    inverse = dict(H='H', X='X', T='Td', S='Sd')
    blocks = {}
    rotations = []
    for row in saved['rows']:
        gap, sequence = row['gap'], row['product_order']
        check(sequence, gap)
        emitted = [g for g in reversed(sequence) if g != 'W']
        for suffix, gates in [('',emitted), ('Inv',[inverse[g] for g in reversed(emitted)])]:
            calls = []
            for start in range(0,len(gates),8):
                chunk=tuple(gates[start:start+8])
                if chunk not in blocks: blocks[chunk]=f'geSynthB{len(blocks)}'
                calls.append(f'  {blocks[chunk]}(q) @ id()')
            body='\n'.join(calls)
            rotations.append(f'gadget geSynthR{gap}{suffix}[q: q + 1](q):\n{body}\n\nspec geSynthR{gap}{suffix}:\n  requires q < dim\n  resource {{ qubits: 1 }}\n')
    for chunk,name in blocks.items():
        body='\n'.join(f'  geSynth{gate}(q) @ id()' for gate in chunk)
        out.append(f'gadget {name}[q: q + 1](q):\n{body}\n\nspec {name}:\n  requires q < dim\n  resource {{ qubits: 1 }}\n')
    out += rotations
    for gap in range(1,CUTOFF+1):
        negative = 'geSynthTd' if gap == 1 else f'geSynthR{gap}'
        positive = 'geSynthT' if gap == 1 else f'geSynthR{gap}Inv'
        # CP(theta): Rz(theta/2) on both, CX, Rz(-theta/2) on target, CX.
        out.append(f'''gadget geSynthCP{gap}[q: max(c, q) + 1](c, q):
  {negative}(c) @ id()
  {negative}(q) @ id()
  CX(c, q)
  {positive}(q) @ id()
  CX(c, q)

spec geSynthCP{gap}:
  requires c < dim ∧ q < dim ∧ c ≠ q
  resource {{ qubits: 2 }}
''')
    return '\n'.join(out)


def error_budget(n_a=2026, n_e=3029):
    with mp.workdps(60):
        kept = sum(max(0,n-gap) for n in (n_a,n_e-n_a) for gap in range(1,CUTOFF+1))
        omitted = sum(mp.pi*max(0,n-gap)/mp.mpf(2)**gap for n in (n_a,n_e-n_a) for gap in range(CUTOFF+1,n))
        physical_calls = n_e*CUTOFF
        synthesis = 3*physical_calls*mp.sqrt(2)*mp.mpf(EPSILON)
        return dict(cutoff=CUTOFF, retained_controlled_rotations=kept,
                    physical_controlled_rotation_calls=physical_calls,
                    omitted_operator_norm_bound=str(omitted), synthesis_operator_norm_bound=str(synthesis),
                    total_operator_norm_bound=str(omitted+synthesis),
                    interpretation='Analytic telescoping upper bound with numerically checked per-sequence errors; not a formal proof or FT failure probability.')


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate',action='store_true')
    args=parser.parse_args()
    if args.generate: generate()
    else:
        sources()
        print(json.dumps(error_budget(),indent=2))
