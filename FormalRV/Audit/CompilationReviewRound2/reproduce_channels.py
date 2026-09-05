"""Independent quantum counterexamples for the second compilation review.

Standard library only. --repo may point at the captured repository snapshot.
These are small instrument/stabilizer calculations, not the compiler's semantics.
"""
import argparse
import json
import math
from pathlib import Path
import re

p = argparse.ArgumentParser()
p.add_argument('--repo', type=Path, default=Path(__file__).resolve().parents[3])
args = p.parse_args()
base = args.repo / 'FormalRV' / 'Examples' / 'Primer'
qec = (base/'01_primer.qec').read_text(encoding='utf-8')
sys = (base/'01_primer.sysprog').read_text(encoding='utf-8')


def section(text, name):
    m = re.search(r'^gadget '+name+r'[\[(]', text, re.M)
    assert m
    rest = text[m.start():]
    end = re.search(r'\n(?:gadget |program[\[:]|spec )', rest)
    return rest[:end.start()] if end else rest


def pauli(state, terms):
    out = [0j]*len(state)
    for b, a in enumerate(state):
        t, phase = b, 1
        for kind, q in terms:
            bit = (t >> q) & 1
            if kind == 'X':
                t ^= 1 << q
            elif kind == 'Z':
                phase *= (-1 if bit else 1)
            elif kind == 'Y':
                phase *= -1j if bit else 1j
                t ^= 1 << q
            else:
                raise ValueError(kind)
        out[t] += phase*a
    return out


def project(state, terms, outcome):
    pv = pauli(state, terms)
    sign = (-1)**outcome
    return [(x+sign*y)/2 for x, y in zip(state, pv)]


def inner(a, b):
    return sum(x.conjugate()*y for x, y in zip(a, b))


def norm(state):
    return inner(state, state).real


# Parse the actual Surface stabilizers and logical Z from the reviewed Code block.
code = qec.split('Surface [[9,1,3]]:', 1)[1].split('  merged', 1)[0]
stabs = [re.findall(r'([XYZ])\[(\d+)\]', s)
         for s in re.findall(r'^    stab\s+(.*)$', code, re.M)]
stabs = [[(kind, int(q)) for kind, q in row] for row in stabs]
assert len(stabs) == 8
logical_z = [(kind, int(q)) for kind, q in
             re.findall(r'([XYZ])\[(\d+)\]', re.search(r'logZ\[0\]\s+(.*)', code).group(1))]
zero = [0j]*512
zero[0] = 1
for stab in stabs:
    zero = project(zero, stab, 0)
zero = project(zero, logical_z, 0)
zero = [a/math.sqrt(norm(zero)) for a in zero]
assert all(abs(inner(zero, pauli(zero, s))-1)<1e-12 for s in stabs)

# Actual mz system body: individual Z measurements, decode, conditional all-X.
body = section(sys, 'mz')
measured = re.findall(r'measure  basis=Z  data\[q0\*9(?: \+ (\d+))?\]', body)
measured = [int(x) if x else 0 for x in measured]
assert measured == [0, 1, 2]
assert 'c[0:2] -> pauli_frame_update  X data[q0*9:q0*9 + 8]' in body
assert 'call ' not in body and 'request_ancilla' not in body
branches = [(zero, 0)]
for q in measured:
    branches = [(project(s, [('Z', q)], bit), parity ^ bit)
                for s, parity in branches for bit in (0, 1)]
outputs = [pauli(s, [('X', q) for q in range(9)]) if parity else s
           for s, parity in branches]
reset_fidelity = sum(abs(inner(zero, s))**2 for s in outputs)
test_stab = [('X', 1), ('X', 2)]
post_stab = sum(inner(s, pauli(s, test_stab)).real for s in outputs)
assert abs(sum(norm(s) for s in outputs)-1)<1e-12
assert abs(reset_fidelity-0.25)<1e-12 and abs(post_stab)<1e-12

# Isolate the extra split correction, assuming the intended Y state and requested
# Pauli measurement are supplied correctly. The source quarter rotation has no X.
probe = section(sys, 'probe')
# The second rotation in probe is a single-data-Z rotation. Its split introduces
# X, whereas its two PPM outcome corrections are Z (as is its trailing sign fix).
assert 'syndrome[178:179] -> pauli_frame_update  X data[0:8]' in probe
assert 'syndrome[178:179] -> pauli_frame_update  Z data[0:8]' in probe
assert 'c[3:5] -> pauli_frame_update  Z data[0:8]' in probe
initial = [1/math.sqrt(2), 0j, 1j/math.sqrt(2), 0j]  # data0 tensor Y+ ancilla1
def quarter_outputs(extra_split_x):
    branches = []
    for s in (0, 1):
        state = project(initial, [('Z', 0), ('Z', 1)], s)
        if extra_split_x and s:
            state = pauli(state, [('X', 0)])
        for t in (0, 1):
            out = project(state, [('X', 1)], t)
            if s:
                out = pauli(out, [('Z', 0)])
            if t:
                out = pauli(out, [('Z', 0)])
            branches.append(out)
    return branches

one_probability = lambda ss: sum(abs(a)**2 for s in ss for b, a in enumerate(s) if b&1)
source_p1 = one_probability(quarter_outputs(False))
split_p1 = one_probability(quarter_outputs(True))
assert abs(source_p1)<1e-12 and abs(split_p1-0.5)<1e-12

print(json.dumps({
    'encoded_reset': {
        'input': 'Surface [[9,1,3]] encoded |0_L>',
        'physical_measurements': measured,
        'expected_final_X1X2': 1,
        'actual_final_X1X2': round(post_stab, 12),
        'fidelity_with_required_encoded_zero': round(reset_fidelity, 12),
    },
    'extra_split_correction_isolation': {
        'assumption': 'Correct resource preparation and requested logical ZZ measurement',
        'source_quarter_rotation_P_data1': round(source_p1, 12),
        'with_emitted_extra_split_X_P_data1': round(split_p1, 12),
    }
}, indent=2))
