"""X6 verification: adversarial checks on X6_runtime_model.py (same inputs, integers, a few MB, about 10 s).

Run:  python X6_verify.py      (prints every number of the "Verification" section of X6.md)
No compiler, lake or VM; no program stage is read.  It imports X6_runtime_model.py with its printing suppressed.
"""
import contextlib
import importlib.util
import io
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('X6', os.path.join(HERE, 'X6_runtime_model.py'))
X = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):
    spec.loader.exec_module(X)
B = X.BASE
ev = X.ev

print('== A. How much the 0 ns match of the M3 units constrains the substitution (COMPUTED)')
# U(M3) = U(Full) - 24 (nZ LZ + nX LX) + c (nZ pZ + nX pX) + (nZ + nX) head.  Unknown scalars: pZ, pX, head, c.
LZ = ev(X.V_LZ, B); LX = ev(X.V_LX, B)
dCX = X.U_CX_FULL - X.U_CX_M3
dT = X.U_T_FULL - X.U_T_M3
print('   drop of the CX unit %s ns, of the Toffoli slot %s ns' % (X.fmt(dCX), X.fmt(dT)))
for c in (23, 24):
    for head in (491000, 481000, 0):
        # CX:      24 (LZ + LX) - c (pZ + pX) - 2 head = dCX
        # Toffoli: 24 (6 LZ + 3 LX) - c (6 pZ + 3 pX) - 9 head = dT
        s = 24 * (LZ + LX) - 2 * head - dCX              # = c (pZ + pX)
        u = 24 * (6 * LZ + 3 * LX) - 9 * head - dT       # = c (6 pZ + 3 pX)
        pz3 = u - 3 * s                                  # = 3 c pZ
        ok = pz3 % (3 * c) == 0 and (s - pz3 // 3) % c == 0
        if ok:
            pz = pz3 // (3 * c); px = s // c - pz
            print('   c = %d, head = %7d: the two units are solved exactly by pZ = %s, pX = %s ns' %
                  (c, head, X.fmt(pz), X.fmt(px)))
        else:
            print('   c = %d, head = %7d: no integer (pZ, pX) solves both units' % (c, head))
print('   reading: with pZ and pX free, two units always fit. The check is real only because pX = 3,641,000 ns is')
print('   read off the trip report independently (replay_trips.txt:859-884) and pZ, head, c = 23 follow the listing form.')

print('\n== B. Port-Z pitch from the trip report alone (COMPUTED on QUOTED replay_trips.txt:751-777)')
meas_end = 4292000 + B['measure_ns']
nxt = meas_end - 881000
print('   this trip\'s measure ends at %s ns; the next trip\'s fanLadderZ starts at %s ns' % (X.fmt(meas_end), X.fmt(nxt)))
first_cz = 4242000 - 182 * B['gate2q_ns']
call = first_cz - B['route_latency_ns'] - 481000
print('   182 CZ ending at 4,242,000 start at %s ns; route and fan ladder before them put the call at %s ns'
      % (X.fmt(first_cz), X.fmt(call)))
print('   pitch = %s - %s = %s ns (the call offset is inferred, not printed in the report)'
      % (X.fmt(nxt), X.fmt(call), X.fmt(nxt - call)))
print('   port X: next H at 518,247,000 - 491,000; this H at 514,115,000; pitch = %s ns (both offsets printed)'
      % X.fmt(514126000 + 182 * B['gate2q_ns'] + 481000 - 491000 - 514115000))

print('\n== C. The window round is the weak assumption: adder if a window round is not parallel (MODEL)')
m3 = X.BD['M3']
S1 = X.S1; S2 = X.S2
d0 = (X.days(S1[0], X.adder_c, S2), X.days(S1[1], X.adder_c, S2))
ceil_ = (d0[1] / X.days(S1[1], 0, S2), d0[0] / X.days(S1[0], 0, S2))
print('   state M3 + S2 + S1 phase 2: %.0f - %.0f d; ceiling x%.2f - x%.2f' % (d0[0], d0[1], ceil_[0], ceil_[1]))
ROUNDS = (('X6 lower: base round', ev(X.V_ROUND, B)),
          ('X6 upper at t: base + bridge layers', None),
          ('port side serial as in M3: pZ + base round', ev(X.V_PZ, B) + ev(X.V_ROUND, B)),
          ('data ladder serial as in Full: LZ + base round', LZ + ev(X.V_ROUND, B)))
print('   %-48s %4s %12s %22s %16s' % ('round', 't', 'window ms', 'adder s (P3 / O7)', 'program gain'))
for nm, rho in ROUNDS:
    for t in X.TS:
        r = rho if rho is not None else ev(X.V_ROUND, B) + X.BRIDGE_DEG[t] * B['gate2q_ns']
        tw = B['reset_ns'] + 24 * r + B['measure_ns'] + B['decoder_latency_ns'] + B['pauli_frame_update_ns']
        a3 = (X.toffoli_windows(t, 'P3') + X.cx_windows(t, 'P3')) * tw / 1e9
        a7 = (X.toffoli_windows(t, 'O7') + X.cx_windows(t, 'O7')) * tw / 1e9
        g = (d0[1] / X.days(S1[1], a7, S2), d0[0] / X.days(S1[0], a3, S2))
        print('   %-48s %4d %12.3f %10.1f / %9.1f     x%.2f - x%.2f' % (nm, t, tw / 1e6, a3, a7, g[0], g[1]))

print('\n== D. Window time at which the adder-only program gain falls to 90 % of the ceiling (MODEL)')
for t in X.TS:
    for var in ('P3', 'O7'):
        n = X.toffoli_windows(t, var) + X.cx_windows(t, var)
        out = []
        for lk in S1:
            rest = lk + S2 + X.copies
            full = rest + X.adder_c
            # gain(A) = (full + f) / (rest + A + f) with f the fixed part in seconds per lookup-addition
            f = X.fixed * X.DAY / X.LA
            a = (full + f) / (0.9 * (full + f) / (rest + f)) - rest - f
            out.append(a / n * 1e3)
        print('   t = %-3d %s: %5d windows; adder budget reached at a window of %.0f - %.0f ms (X6 lower 24.3 ms)'
              % (t, var, n, min(out), max(out)))

print('\n== E. Small statements re-derived (COMPUTED / MODEL as in X6.md)')
for t in X.TS:
    lo = X.secs(X.RESULT[(t, 'P3', 'lb')]); hi = X.secs(X.RESULT[(t, 'O7', 'ub')])
    la = (S1[0] + lo + S2 + X.copies, S1[1] + hi + S2 + X.copies, S1[0] + hi + S2 + X.copies)
    print('   t = %-3d adder share of a lookup-addition: %.2f %% (P3 lower, low lookup) to %.2f %% (O7 upper, high lookup);'
          ' O7 upper with the low lookup %.2f %%' % (t, 100 * lo / la[0], 100 * hi / la[1], 100 * hi / la[2]))
for var, tag in (('P3', 'lb'), ('O7', 'ub')):
    lk = S1[0] if tag == 'lb' else S1[1]
    a64 = X.secs(X.RESULT[(64, var, tag)]); a256 = X.secs(X.RESULT[(256, var, tag)])
    p64 = X.days(lk, a64, S2); p256 = X.days(lk, a256, S2)
    g64 = X.days(lk, a64, X.R4.unlookup(True, 64)); g256 = X.days(lk, a256, X.R4.unlookup(True, 256))
    print('   t = 256 against t = 64 (%s %s): adder only %.2f %%; with the fix-up grid %.2f %%'
          % (var, tag, 100 * (p64 / p256 - 1), 100 * (g64 / g256 - 1)))
mach = dict(B); mach['decoder_latency_ns'] = B['decoder_latency_ns'] * X.BITS_ZZ64 // X.BITS_TODAY
hi = X.secs(ev(X.adder_window_vec(64, 'O7', X.BRIDGE_DEG[64]), mach))
print('   decode-by-bits illustration, t = 64 O7 upper: %.1f s = %.2f %% (high lookup) or %.2f %% (low lookup) of a lookup-addition'
      % (hi, 100 * hi / (S1[1] + hi + S2 + X.copies), 100 * hi / (S1[0] + hi + S2 + X.copies)))
print('   E for a port-X merge reference: %.3f (port Z: %.3f)' %
      (X.U_T_M3 / ev(X.add((1, X.V_HEAD), (24, X.V_PX), (24, X.V_ROUND)), B), X.U_T_M3 / X.MERGE_M3))
print('\ndone')
