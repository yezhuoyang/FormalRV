"""X6: runtime model of the CainXu2026 adder (qclaRunwayAddC) at the RSA-2048 paper point.

Read-only arithmetic on installed text files; no compiler, lake or VM. Integers and a few lists: a few MB, < 5 s.
Run:  python X6_runtime_model.py            (from any directory; prints every number of X6.md)

Labels printed with each block:
  READ      parsed from a breakdown / runtime / machine file by this script
  QUOTED    typed in from a cited note (file:line in X6.md); checked here against READ values where possible
  COMPUTED  exact integer arithmetic on READ and QUOTED values
  MODEL     an assumption-laden formula; the assumptions are listed in X6.md section 4
"""
import contextlib
import importlib.util
import io
import os
import re
import sys
from math import ceil

sys.dont_write_bytecode = True                     # the import of R4's script must not write into notes/

HERE = os.path.dirname(os.path.abspath(__file__))
PLAN = os.path.dirname(HERE)
SYSTEM = os.path.normpath(os.path.join(PLAN, '..', '..', 'System'))
DAY = 86400.0


# ----------------------------------------------------------------------------------------------- readers
def read_machine(path):
    with open(path) as f:
        line = f.readline()
    return {k: int(v) for k, v in re.findall(r'(\w+_ns): (\d+) ns', line)}


def read_breakdown(path):
    """first occurrence of each `name: N ns` line"""
    out = {}
    with open(path) as f:
        for ln in f:
            m = re.match(r'\s*(\w+): ([\d,]+) ns', ln)
            if m and m.group(1) not in out:
                out[m.group(1)] = int(m.group(2).replace(',', ''))
    return out


def read_end(path):
    with open(path) as f:
        for ln in f:
            m = re.match(r'program end: ([\d,]+) ns', ln)
            if m:
                return int(m.group(1).replace(',', ''))
    raise ValueError(path)


def fmt(ns):
    return '{:,}'.format(ns)


def secs(ns):
    return ns / 1e9


POINTS = {
    'Full': ('Full', 'runtime_breakdown_at_paper_point.txt', 'runtime_at_paper_point.txt'),
    'gate2q_5us': ('Sensitivity/gate2q_5us', 'runtime_breakdown_at_paper_point.txt', 'runtime_at_paper_point.txt'),
    'gate2q_100us': ('Sensitivity/gate2q_100us', 'runtime_breakdown_at_paper_point.txt', 'runtime_at_paper_point.txt'),
    'measure_1ms': ('Sensitivity/measure_1ms', 'runtime_breakdown_at_paper_point.txt', 'runtime_at_paper_point.txt'),
    'decoder_10ms': ('Sensitivity/decoder_10ms', 'runtime_breakdown_at_paper_point.txt', 'runtime_at_paper_point.txt'),
}
MACH = {}; BD = {}; END = {}
for name, (d, b, r) in POINTS.items():
    MACH[name] = read_machine(os.path.join(SYSTEM, d, 'CainXu2026.machine'))
    BD[name] = read_breakdown(os.path.join(SYSTEM, d, b))
    END[name] = read_end(os.path.join(SYSTEM, d, r))
M3DIR = os.path.join(SYSTEM, 'Milestones', 'M3_fanout_fan_s3_minarms')
BD['M3'] = read_breakdown(os.path.join(M3DIR, 'runtime_breakdown_at_paper_point.UNACCEPTED.txt'))
END['M3'] = read_end(os.path.join(M3DIR, 'runtime_at_paper_point.UNACCEPTED.txt'))
BD['M2b'] = read_breakdown(os.path.join(SYSTEM, 'Milestones', 'M2b_s3_minarms',
                                        'runtime_breakdown_at_paper_point.UNACCEPTED.txt'))
MACH['M3'] = MACH['M2b'] = MACH['Full']          # the milestones were compiled on Full/CainXu2026.machine
BASE = MACH['Full']

print('== 0. Machine (READ, Full/CainXu2026.machine):',
      ', '.join('%s=%d' % (k, v) for k, v in sorted(BASE.items())))

# ----------------------------------------------------------------------------------------------- 1. identities
# adder = N_slot * U_T + N_CX * U_CX + C0.
#   U_CX : the lattice-surgery CX unit; copyWindowTo is 5 of them back to back (QUOTED sensitivity_notes.md:44).
#   C0   : 4,170,000 ns; read here as 4,170 route latencies (2 per adder bit; MODEL reading, exact at every point).
#   N_CX : 8,339 CX (QUOTED R4_program_demand.md:97, COUNTED there from the .qec).
#   N_slot: Toffoli slots; solved below, must come out an integer.
N_CX = 8339
C0 = 4170 * BASE['route_latency_ns']
U_T_FULL_QUOTED = 7030869000                      # QUOTED sensitivity_notes.md:45 (qclaPLevel pitch literal)
print('\n== 1. Exact identities on the breakdown files (COMPUTED)')
print('   adder = N_slot*U_T + %d*U_CX + %s ns,  U_CX = copyWindowTo/5' % (N_CX, fmt(C0)))
UNIT = {}
for name in ('Full', 'M2b', 'M3'):
    ucx, rem = divmod(BD[name]['copyWindowTo'], 5)
    assert rem == 0
    body = BD[name]['qclaRunwayAddC'] - N_CX * ucx - C0
    if name in ('Full', 'M2b'):
        n, rem = divmod(body, U_T_FULL_QUOTED)
        ut = U_T_FULL_QUOTED
    else:
        n = UNIT['M2b'][0]                         # same packed schedule (s3 + min-arms) as M2b
        ut, rem = divmod(body, n)
    UNIT[name] = (n, ut, ucx)
    print('   %-4s adder %s ns = %d x %s + %d x %s + %s   (remainder %d ns)'
          % (name, fmt(BD[name]['qclaRunwayAddC']), n, fmt(ut), N_CX, fmt(ucx), fmt(C0), rem))
    assert rem == 0
N_FULL, U_T_FULL, U_CX_FULL = UNIT['Full']
N_PACK, U_T_M3, U_CX_M3 = UNIT['M3']
print('   Toffoli slots: Full %d (longest-trip pitch), packed %d (M2b, M3); R4 counts 20,758 Toffolis in the .qec,'
      ' so %d packed slots are not explained here' % (N_FULL, N_PACK, N_PACK - 20758))
print('   M3 Toffoli slot U_T = %s ns = %.6f s (R4 derived 1.2485 s with 20,758 slots); M3 CX = %s ns'
      % (fmt(U_T_M3), secs(U_T_M3), fmt(U_CX_M3)))

# ----------------------------------------------------------------------------------------------- 2. unit field vectors
FIELDS = ('reset_ns', 'gate1q_ns', 'route_latency_ns', 'gate2q_ns', 'measure_ns', 'decoder_latency_ns',
          'pauli_frame_update_ns')


def vec(reset=0, g1=0, route=0, g2=0, meas=0, dec=0, frame=0):
    return dict(zip(FIELDS, (reset, g1, route, g2, meas, dec, frame)))


def ev(v, mach):
    return sum(v[f] * mach[f] for f in FIELDS)


def add(*terms):
    """terms: (coefficient, vector)"""
    out = vec()
    for c, v in terms:
        for f in FIELDS:
            out[f] += c * v[f]
    return out


def show(v):
    return ', '.join('%s %d' % (f.replace('_ns', '').replace('_latency', '').replace('pauli_frame_update', 'frame'),
                                v[f]) for f in FIELDS)


# QUOTED: gap_audit_notes_2026_10_05/sensitivity_notes.md:38-45 (critical-chain counts of the installed listing)
V_ROUND = vec(reset=1, route=1, g1=1, g2=22, meas=1)                     # surfaceRound, 951,000 ns
V_LZ = vec(route=1, g2=1532)                                            # logicalLadderZ, 30,641,000 ns
V_LX = vec(route=1, g2=1486)                                            # logicalLadderX, 29,721,000 ns
V_CX_FULL = vec(reset=121, g1=123, route=195, g2=75200, meas=122, dec=1, frame=3)
V_T_FULL = vec(reset=484, g1=493, route=804, g2=338766, meas=486, dec=7, frame=15)
print('\n== 2. Unit vectors in machine fields')
print('   Full (QUOTED sensitivity_notes.md:38-45), evaluated on the machine file (COMPUTED):')
for nm, v, want in (('surfaceRound', V_ROUND, 951000), ('logicalLadderZ', V_LZ, 30641000),
                    ('logicalLadderX', V_LX, 29721000), ('CX unit', V_CX_FULL, U_CX_FULL),
                    ('Toffoli slot', V_T_FULL, U_T_FULL)):
    got = ev(v, BASE)
    print('     %-15s %s ns  [%s]  residual %d ns' % (nm, fmt(got), show(v), got - want))
    assert got == want

# M3 vectors (MODEL, zero fitted parameters): the Full vector with every data-side serial ladder replaced.
#   Full merge with a data factor: 24 trips at the pitch of the ladder call (L), then a tail: the port-side gates
#   of the last trip.  M3 (fan-ladders): the ladder call is the fan ladder F = route + 24 g2 (481,000 ns, READ from
#   the M3 breakdown), and the trip pitch is the port side:
#     port Z:  pZ = route + 182 CZ + CNOT + H + CNOT = route + 184 g2 + g1 = 3,691,000 ns
#     port X:  pX = route + 182 CNOT                 = route + 182 g2      = 3,641,000 ns
#   (both read off the op times quoted in M3 replay_trips.txt, see X6.md section 2.3), plus a head H + F per merge.
#   Toffoli: 9 two-body merges; data ladders 6 Z + 3 X; port side 6 Z + 3 X.  CX: 1 + 1 and 1 + 1.
V_F = vec(route=1, g2=24)
V_PZ = vec(route=1, g2=184, g1=1)
V_PX = vec(route=1, g2=182)
V_HEAD = add((1, V_F), (1, vec(g1=1)))
assert ev(V_F, BASE) == BD['M3']['fanLadderZ'] == BD['M3']['fanLadderX'] == 481000


def m3_from_full(v_full, nz_data, nx_data, nz_port, nx_port):
    return add((1, v_full), (-24 * nz_data, V_LZ), (-24 * nx_data, V_LX),
               (23 * nz_port, V_PZ), (23 * nx_port, V_PX), (nz_port + nx_port, V_HEAD))


V_T_M3 = m3_from_full(V_T_FULL, 6, 3, 6, 3)
V_CX_M3 = m3_from_full(V_CX_FULL, 1, 1, 1, 1)
print('   M3 (MODEL: Full vector, serial data ladders -> fan ladder + port-side pitch), against the exact M3 units:')
for nm, v, want in (('CX unit', V_CX_M3, U_CX_M3), ('Toffoli slot', V_T_M3, U_T_M3)):
    got = ev(v, BASE)
    print('     %-15s %s ns  [%s]  residual %d ns' % (nm, fmt(got), show(v), got - want))
    assert got == want


def shares(v, mach=BASE):
    tot = ev(v, mach)
    return {f: v[f] * mach[f] / tot for f in FIELDS}


def adder_vec(n_slot, v_t, v_cx):
    return add((n_slot, v_t), (N_CX, v_cx), (4170, vec(route=1)))


A_FULL = adder_vec(N_FULL, V_T_FULL, V_CX_FULL)
A_M2B = adder_vec(N_PACK, V_T_FULL, V_CX_FULL)
A_M3 = adder_vec(N_PACK, V_T_M3, V_CX_M3)
for nm, v in (('Full', A_FULL), ('M2b', A_M2B), ('M3', A_M3)):
    got = ev(v, BASE)
    print('   adder %-4s from vectors: %s ns = %.3f s; residual vs breakdown %d ns' %
          (nm, fmt(got), secs(got), got - BD[nm]['qclaRunwayAddC']))
    assert got == BD[nm]['qclaRunwayAddC']
print('   time shares of the Toffoli slot: Full  %s' %
      ', '.join('%s %.4f' % (f[:-3], s) for f, s in shares(V_T_FULL).items()))
print('                                    M3    %s' %
      ', '.join('%s %.4f' % (f[:-3], s) for f, s in shares(V_T_M3).items()))

# ----------------------------------------------------------------------------------------------- 3. compiled sensitivity
print('\n== 3. The linear model against the four COMPILED sensitivity points (installed pass set, same as Full)')
print('   point           quantity     compiled (READ)                model (COMPUTED)               model/compiled')
for name in ('gate2q_5us', 'gate2q_100us', 'measure_1ms', 'decoder_10ms'):
    mach = MACH[name]
    cx_c = BD[name]['copyWindowTo'] // 5
    cx_m = ev(V_CX_FULL, mach)
    ad_c = BD[name]['qclaRunwayAddC']
    ad_m = ev(A_FULL, mach)
    ut_c, rem = divmod(ad_c - N_CX * cx_c - C0, N_FULL)
    ut_m = ev(V_T_FULL, mach)
    print('   %-14s  CX unit      %28s  %28s  %.6f' % (name, fmt(cx_c), fmt(cx_m), cx_m / cx_c))
    print('   %-14s  Toffoli slot %28s  %28s  %.6f   (identity remainder %d)' % (name, fmt(ut_c), fmt(ut_m),
                                                                                 ut_m / ut_c, rem))
    print('   %-14s  adder        %28s  %28s  %.6f' % (name, fmt(ad_c), fmt(ad_m), ad_m / ad_c))
print('   compiled elasticities (finite differences on READ values; x = field ratio, y = time ratio, e = (y-1)/(x-1)):')
print('   %-14s %10s %10s %10s %10s %10s' % ('point', 'program', 'lookup', 'adder', 'unlookup', 'model adder'))
for name, fld in (('gate2q_5us', 'gate2q_ns'), ('gate2q_100us', 'gate2q_ns'), ('measure_1ms', 'measure_ns'),
                  ('decoder_10ms', 'decoder_latency_ns')):
    x = MACH[name][fld] / BASE[fld]
    row = [END[name] / END['Full']] + [BD[name][k] / BD['Full'][k] for k in ('unaryQROMSegCoh', 'qclaRunwayAddC',
                                                                            'cxUnlookup')]
    row.append(ev(A_FULL, MACH[name]) / ev(A_FULL, BASE))
    print('   %-14s %s' % (name, ' '.join('%10.5f' % ((y - 1) / (x - 1)) for y in row)))
print('   model shares of the adder (= elasticity at the base point):')
for nm, v in (('Full', A_FULL), ('M3 (MODEL)', A_M3)):
    s = shares(v)
    print('     %-11s gate2q %.4f  measure %.4f  decoder %.5f  reset %.4f  gate1q %.4f  route %.5f'
          % (nm, s['gate2q_ns'], s['measure_ns'], s['decoder_latency_ns'], s['reset_ns'], s['gate1q_ns'],
             s['route_latency_ns']))

# ----------------------------------------------------------------------------------------------- 4. layer counts
# The adder's layers are taken from R4's transcription of the .qec index formulas (notes/R4_program_demand_model.py);
# the module is imported with its printing suppressed, so nothing is duplicated here.
spec = importlib.util.spec_from_file_location('R4', os.path.join(PLAN, 'notes', 'R4_program_demand_model.py'))
R4 = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):
    spec.loader.exec_module(R4)
LAYERS = R4.qcla_layers(R4.wBase, R4.ancZone)         # register w, as in R4's runtime model
TL = [g for (_, k, g) in LAYERS if k == 'T']
CL = [g for (_, k, g) in LAYERS if k == 'C']
N_TOF = sum(len(g) for g in TL)
assert N_TOF == 20758 and sum(len(g) for g in CL) == N_CX


def maxblock(pairs):
    """pairs: iterable of (logical qubit, multiplicity); largest number of factors on one LP24 block"""
    c = {}
    for q, m in pairs:
        c[R4.blk(q)] = c.get(R4.blk(q), 0) + m
    return max(c.values()) if c else 0


def cl(m, t):
    return ceil(m / t) if m else 0


def toffoli_windows(t, variant):
    """Windows on the critical path of the 84 Toffoli layers.  A Toffoli (a, b, tg): controls a, b (Z), target tg (X).
    variant 'P3': the paper's count, CX:763-766: one teleport layer, two fix-up layers, each a single window per
                  ceil(m/t) with m = all data factors of the layer on one block; readouts not charged.
    variant 'O5': our .qec as written (R4 section 1), letter-consistent windows (design 2.5):
                  teleport {Z a, Z b | X tg}; fix-up 1 {Z b, Z a, Z a}; fix-up 2 {X tg, X tg | Z b}; readouts free.
    variant 'O7': O5 plus one window time per layer for each of the two port-block readout stages (3 X[LA], 3 Z[LA]).
    """
    n = 0
    for g in TL:
        A = [q[0] for q in g]; B = [q[1] for q in g]; X = [q[2] for q in g]
        if variant == 'P3':
            n += 3 * cl(maxblock([(q, 1) for q in A + B + X]), t)
            continue
        n += cl(maxblock([(q, 1) for q in A + B]), t) + cl(maxblock([(q, 1) for q in X]), t)
        n += cl(maxblock([(q, 2) for q in A] + [(q, 1) for q in B]), t)
        n += cl(maxblock([(q, 2) for q in X]), t) + cl(maxblock([(q, 1) for q in B]), t)
        if variant == 'O7':
            n += 2
    return n


def cx_windows(t, variant):
    """CX (c, x) = Z[c]Z[LA], X[LA]X[x], Z[LA].  P3: 2 windows per ceil(m/t) (paper: 2 tau_s).  O5: letter windows.
    O7: plus the port readout."""
    n = 0
    for g in CL:
        Cq = [q[0] for q in g]; Xq = [q[1] for q in g]
        if variant == 'P3':
            n += 2 * cl(maxblock([(q, 1) for q in Cq + Xq]), t)
            continue
        n += cl(maxblock([(q, 1) for q in Cq]), t) + cl(maxblock([(q, 1) for q in Xq]), t)
        if variant == 'O7':
            n += 1
    return n


def steps(t):
    """R4's step count: sum over Toffoli layers of ceil(m/t), m = all data factors of the layer on one block"""
    return sum(cl(maxblock([(q, 1) for tup in g for q in tup]), t) for g in TL)


TS = (8, 64, 256)
print('\n== 4. Window counts of one addition (COMPUTED from R4\'s layer formulas; register w)')
print('   %d Toffoli layers, %d Toffolis; %d CX layers, %d CX' % (len(TL), N_TOF, len(CL), N_CX))
print('   %-6s %12s | Toffoli windows %8s %8s %8s | CX windows %6s %6s %6s' %
      ('t', 'steps S_T(t)', 'P3', 'O5', 'O7', 'P3', 'O5', 'O7'))
for t in (1,) + TS + (1480,):
    print('   %-6d %12d | %24d %8d %8d | %17d %6d %6d' %
          (t, steps(t), toffoli_windows(t, 'P3'), toffoli_windows(t, 'O5'), toffoli_windows(t, 'O7'),
           cx_windows(t, 'P3'), cx_windows(t, 'O5'), cx_windows(t, 'O7')))

# ----------------------------------------------------------------------------------------------- 5. window time
# MODEL.  tau_w = reset (ancilla preparation) + r * rho_w + measure (split) + decode + frame update
#         rho_w = reset + route + g1 + (22 + b) g2 + measure        b = extra gate layers of a bridge qubit
#   b = 0     : the merged round is as deep as the base round (lower bound, design section 5)
#   b = deg(t): one layer per site of the heaviest bridge qubit, design table C (design:351-362):
#               largest bridge weight found + 1 = 8 (t = 8), 43 (t = 64), 146 (t = 256).  X1 replaces these.
BRIDGE_DEG = {8: 8, 64: 43, 256: 146}


def v_window(b, r=24):
    rho = add((1, V_ROUND), (b, vec(g2=1)))
    return add((1, vec(reset=1)), (r, rho), (1, vec(meas=1, dec=1, frame=1)))


def adder_window_vec(t, variant, b, r=24):
    return add((toffoli_windows(t, variant) + cx_windows(t, variant), v_window(b, r)))


# compiled two-body merge used as the reference of the round-time factor (COMPUTED from the vectors of section 2):
#   Full: 24 x (Z ladder + base round); M3: head + 24 x (port-Z pitch + base round)
V_MERGE_FULL = add((24, V_LZ), (24, V_ROUND))
V_MERGE_M3 = add((1, V_HEAD), (24, V_PZ), (24, V_ROUND))
print('\n== 5. One window against one compiled merge')
print('   compiled two-body merge (COMPUTED): Full %s ns, M3 %s ns' % (fmt(ev(V_MERGE_FULL, BASE)),
                                                                       fmt(ev(V_MERGE_M3, BASE))))
print('   merge-equivalents per compiled Toffoli slot E = U_T / merge: Full %.3f, M3 %.3f'
      % (U_T_FULL / ev(V_MERGE_FULL, BASE), U_T_M3 / ev(V_MERGE_M3, BASE)))
for t in TS:
    lo = ev(v_window(0), BASE); hi = ev(v_window(BRIDGE_DEG[t]), BASE)
    print('   window (MODEL), r = 24, t = %-3d: round %d - %d ns, window %s - %s ns'
          % (t, ev(add((1, V_ROUND)), BASE), ev(add((1, V_ROUND), (BRIDGE_DEG[t], vec(g2=1))), BASE), fmt(lo), fmt(hi)))

# ----------------------------------------------------------------------------------------------- 6. three factors
print('\n== 6. Adder with windows and the three factors (MODEL on the M3 base; identity: gain = F_par * F_ops * F_round)')
print('   F_par   = packed Toffoli slots / window steps S_T(t)                         (parallelism)')
print('   F_ops   = E / (windows per step), E = merge-equivalents per compiled Toffoli   (operations charged)')
print('   F_round = compiled merge / window                                              (round time)')
print('   (the three factors are stated for the Toffoli part; the adder column also contains the CX layers)')
T_PART_M3 = N_PACK * U_T_M3
ADD_M3 = BD['M3']['qclaRunwayAddC']
MERGE_M3 = ev(V_MERGE_M3, BASE)
RESULT = {}
print('   %-4s %-3s %-5s %10s %9s %8s %8s %8s %9s' % ('t', 'var', 'round', 'adder s', 'gain', 'F_par', 'F_ops',
                                                      'F_round', 'Tof gain'))
for t in TS:
    for variant in ('P3', 'O5', 'O7'):
        for tag, b in (('lb', 0), ('ub', BRIDGE_DEG[t])):
            tw = ev(v_window(b), BASE)
            nT = toffoli_windows(t, variant); nC = cx_windows(t, variant)
            ad = (nT + nC) * tw
            st = steps(t)
            f_par = N_PACK / st
            f_ops = (U_T_M3 / MERGE_M3) / (nT / st)
            f_round = MERGE_M3 / tw
            tof_gain = T_PART_M3 / (nT * tw)
            assert abs(f_par * f_ops * f_round / tof_gain - 1) < 1e-12
            RESULT[(t, variant, tag)] = ad
            print('   %-4d %-3s %-5s %10.1f %9.1f %8.2f %8.3f %8.3f %9.1f'
                  % (t, variant, tag, secs(ad), ADD_M3 / ad, f_par, f_ops, f_round, tof_gain))
print('   the same decomposition for the two calibrations of the design (design:822-831) and for R4, at t = 64:')
st = steps(64)
for nm, step_ns in (('design, step = compiled Toffoli slot', U_T_M3),
                    ('R4, step = 3 tau_lo (tau = 36.1 ms)', 3 * 36.1e6), ('R4, step = 3 tau_hi (tau = 144.1 ms)', 3 * 144.1e6)):
    print('     %-38s Toffoli part %8.1f s; F_par %.2f; F_ops*F_round %.3f'
          % (nm, st * step_ns / 1e9, N_PACK / st, U_T_M3 / step_ns))
print('   t = 1 check: no windows, the model is the identity of section 1: %s ns' % fmt(ev(A_M3, BASE)))
# What part of the gain needs no window (MODEL): the M3 merge pitch is the 182 serial port-side gates.  If the
# port row were driven by a fan ladder like the data row (not an existing option: fan-ladders covers the symbolic
# helper only, R3_lp24_and_compiler.md:327-331), the pitch would be  route + 26 g2 + g1  (port Z) or
# route + 24 g2  (port X), everything else unchanged.
V_PZ2 = vec(route=1, g2=26, g1=1); V_PX2 = vec(route=1, g2=24)
V_T_PORT = add((1, V_T_M3), (-23 * 6, V_PZ), (-23 * 3, V_PX), (23 * 6, V_PZ2), (23 * 3, V_PX2))
V_CX_PORT = add((1, V_CX_M3), (-23, V_PZ), (-23, V_PX), (23, V_PZ2), (23, V_PX2))
A_PORT = adder_vec(N_PACK, V_T_PORT, V_CX_PORT)
ADD_PORT = ev(A_PORT, BASE)
print('   no windows, port-side fan ladder (MODEL): Toffoli slot %s ns, CX %s ns, adder %.1f s (x%.2f on M3)'
      % (fmt(ev(V_T_PORT, BASE)), fmt(ev(V_CX_PORT, BASE)), secs(ADD_PORT), ADD_M3 / ADD_PORT))

# ----------------------------------------------------------------------------------------------- 7. program
LA = R4.LA
print('\n== 7. Program at the paper point (MODEL): days = (lookup + adder + unlookup + copies) x %d / 86400 + fixed' % LA)
m3 = BD['M3']
copies = 4 * m3['copyWindowTo'] / 1e9
fixed = (END['M3'] - m3['cxModExp']) / 1e9 / DAY + (m3['cxModExp'] / 1e9 - LA * m3['cxLaAt'] / 1e9) / DAY
lookup_c = m3['unaryQROMSegCoh'] / 1e9; unlookup_c = m3['cxUnlookup'] / 1e9; adder_c = ADD_M3 / 1e9
chk = (lookup_c + adder_c + unlookup_c + copies) * LA / DAY + fixed
print('   identity check on M3 (READ): %.3f d against program end %.3f d; fixed part %.2f d'
      % (chk, END['M3'] / 1e9 / DAY, fixed))
S1 = R4.lookup('ph2')                                # QUOTED R4 MODEL: tree + 1,024 x (0.3 .. 1.8 s)
S2 = R4.unlookup(True, 1)                            # QUOTED R4 MODEL: one phase-fix-up pass per unlookup
print('   S1 phase 2 lookup %.0f - %.0f s (QUOTED R4 model, unbuilt); S2 unlookup %.0f s (QUOTED R4 model, unbuilt)'
      % (S1[0], S1[1], S2))


def days(lk, ad, ul):
    return (lk + ad + ul + copies) * LA / DAY + fixed


STATES = (('M3 as compiled', (lookup_c, lookup_c), unlookup_c, False),
          ('M3 + S2', (lookup_c, lookup_c), S2, True),
          ('M3 + S2 + S1 phase 2', S1, S2, True))
print('   %-22s %-26s %13s %19s %23s %12s' % ('state', 'windows', 'adder s', 'unlookup s', 'program d', 'gain'))
for nm, lk, ul, s2 in STATES:
    d0 = (days(lk[0], adder_c, ul), days(lk[1], adder_c, ul))
    print('   %-22s %-26s %13.0f %19.0f %11.0f - %9.0f %12s' % (nm, 'none (t = 1)', adder_c, ul, d0[0], d0[1], '-'))
    print('   %-22s %-26s %13.0f %19.0f %11.0f - %9.0f   x%.2f-%.2f' %
          (nm, 'adder free (ceiling)', 0, ul, days(lk[0], 0, ul), days(lk[1], 0, ul),
           d0[1] / days(lk[1], 0, ul), d0[0] / days(lk[0], 0, ul)))
    pf = secs(ADD_PORT)
    print('   %-22s %-26s %13.0f %19.0f %11.0f - %9.0f   x%.2f-%.2f' %
          (nm, 'none; port fan ladder', pf, ul, days(lk[0], pf, ul), days(lk[1], pf, ul),
           d0[1] / days(lk[1], pf, ul), d0[0] / days(lk[0], pf, ul)))
    for t in TS:
        lo = secs(RESULT[(t, 'P3', 'lb')]); hi = secs(RESULT[(t, 'O7', 'ub')])
        a = (days(lk[0], lo, ul), days(lk[1], hi, ul))
        print('   %-22s %-26s %6.0f-%6.0f %19.0f %11.0f - %9.0f   x%.2f-%.2f'
              % (nm, 'adder only, t = %d' % t, lo, hi, ul, a[0], a[1], d0[1] / a[1], d0[0] / a[0]))
        ulw = R4.unlookup(s2, t)                     # QUOTED R4 model: grid layers of 32 CZ at the compiled CZ-slot unit
        b = (days(lk[0], lo, ulw), days(lk[1], hi, ulw))
        print('   %-22s %-26s %6.0f-%6.0f %19.0f %11.0f - %9.0f   x%.2f-%.2f'
              % (nm, 'adder + fix-up grid, t = %d' % t, lo, hi, ulw, b[0], b[1], d0[1] / b[1], d0[0] / b[0]))

# ----------------------------------------------------------------------------------------------- 8. sensitivity
print('\n== 8. Sensitivity of the adder to gate2q_ns, measure_ns, decoder_latency_ns (other fields at Full values)')
SWEEP = (('base', {}), ('gate2q 5 us', {'gate2q_ns': 5000}), ('gate2q 100 us', {'gate2q_ns': 100000}),
         ('measure 1 ms', {'measure_ns': 1000000}), ('decoder 10 ms', {'decoder_latency_ns': 10000000}))
CASES = [('Full compiled (READ)', None), ('Full linear model', A_FULL), ('M3 linear model', A_M3)]
for t in TS:
    CASES.append(('windows t=%d P3 lb' % t, adder_window_vec(t, 'P3', 0)))
    CASES.append(('windows t=%d O7 ub' % t, adder_window_vec(t, 'O7', BRIDGE_DEG[t])))
READ_PT = {'base': 'Full', 'gate2q 5 us': 'gate2q_5us', 'gate2q 100 us': 'gate2q_100us',
           'measure 1 ms': 'measure_1ms', 'decoder 10 ms': 'decoder_10ms'}
print('   adder seconds (ratio to base)')
print('   %-22s' % 'case' + ''.join('%22s' % s for s, _ in SWEEP))
for nm, v in CASES:
    row = []
    for s, ch in SWEEP:
        mach = dict(BASE); mach.update(ch)
        row.append(BD[READ_PT[s]]['qclaRunwayAddC'] if v is None else ev(v, mach))
    print('   %-22s' % nm + ''.join('%13.1f (%6.3f)' % (secs(x), x / row[0]) for x in row))
print('   shares at the base point (= elasticities of the model):')
for nm, v in CASES[1:]:
    s = shares(v)
    print('   %-22s gate2q %.3f  measure %.3f  decoder %.4f  reset %.3f  gate1q %.4f  route %.5f'
          % (nm, s['gate2q_ns'], s['measure_ns'], s['decoder_latency_ns'], s['reset_ns'], s['gate1q_ns'],
             s['route_latency_ns']))
print('   rounds per window r (MODEL), t = 64, P3 lb / O7 ub: ' + '; '.join(
    'r = %d: %.1f / %.1f s' % (r, secs(ev(adder_window_vec(64, 'P3', 0, r), BASE)),
                               secs(ev(adder_window_vec(64, 'O7', BRIDGE_DEG[64], r), BASE))) for r in (16, 24)))
# decode cost that grows with the band (illustration for decision D5; the rate is NOT a machine value):
#   decode = decoder_latency x (window bits / bits of today's two-block merge), bits QUOTED design:100-104
BITS_TODAY = 183504; BITS_ZZ64 = 6276955
mach = dict(BASE); mach['decoder_latency_ns'] = BASE['decoder_latency_ns'] * BITS_ZZ64 // BITS_TODAY
print('   decode charged in proportion to syndrome bits (illustration, t = 64 ZZ window, x%.1f = %s ns per decode): '
      'P3 lb %.1f s, O7 ub %.1f s' % (BITS_ZZ64 / BITS_TODAY, fmt(mach['decoder_latency_ns']),
                                      secs(ev(adder_window_vec(64, 'P3', 0), mach)),
                                      secs(ev(adder_window_vec(64, 'O7', BRIDGE_DEG[64]), mach))))
print('\ndone')
