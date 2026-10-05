"""Re-check of S4 (attribution ATT-05/06): which part of a surgery unit shrinks when merge rounds go 31.6 ms -> r.
Timeline constants read from the listing (L = joined CainXu2026.sysprog):
 CX (fan-out leaf, L:3911161-3911867): |+> patch prep 24x0.951 ms (L:3911166), ZZ ladders 24x30.641 ms (L:3911172),
   rounds 24x0.951 (L:3911364), XX ladders 24x29.721 (L:3911375), rounds (L:3911568), patch Z readout 24x1.131 ms
   cat (L:3911579) + 24 rounds (L:3911863); end 1,576.424 ms.
 Toffoli (qclaPLevel arm, attribution_g_qclaPLevel.txt): CCZ part ends 2,306.8 ms (3 merges), 3 `when` fix-up arms
   start 2,306.8 / 3,874.1 / 5,441.5 ms, end 7,030.869 ms; each arm = prep + 2 merges + patch readout."""
ZZ=24*(30.641+0.951); XX=24*(29.721+0.951)          # ms, merge incl. its 24 surface rounds
cx=1576.424; cx_fixed=cx-(ZZ+XX)
tof=7030.869
ccz=2306.8; ccz_fixed=ccz-(2*ZZ+XX)
arms=[3874.1-2306.8, 5441.5-3874.1, tof-5441.5]
arm_fixed=[arms[0]-(ZZ+XX), arms[1]-(ZZ+XX), arms[2]-2*ZZ]
tof_fixed=ccz_fixed+sum(arm_fixed); tof_merges=9
print(f'CX {cx:.1f} ms = ZZ {ZZ:.1f} + XX {XX:.1f} + non-merge {cx_fixed:.1f} ms ({100*cx_fixed/cx:.1f}%)')
print(f'Toffoli {tof:.1f} ms: CCZ part {ccz:.1f} (non-merge {ccz_fixed:.1f}), arms {[round(a,1) for a in arms]} (non-merge {[round(a,1) for a in arm_fixed]}); total non-merge {tof_fixed:.1f} ms ({100*tof_fixed/tof:.1f}%)')
NLA=506616; D=86400
T3={'tof':20758*tof/1e3,'adder_cx':159016.7-20758*tof/1e3,'unary':17952.6,'hx':14985.9,'fix':3255.1,'fan':1614.3,'pp':2215.9,'oth':31.3}
print('T3', round(sum(T3.values()),1))
for r in (1.0,1.25,1.5):
    m=24*r
    t_tof=(tof_merges*m+tof_fixed)/1e3
    f_tof=tof/1e3/t_tof
    t_cx=(2*m+cx_fixed)/1e3; f_cx=cx/1e3/t_cx
    # generic surgery unit: same non-merge share as the Toffoli/CX average (~4.5%), merge ~750 ms
    def gen(T,f=0.045): return T*(f+(1-f)*m/750.0)
    T4=T3['tof']/f_tof + T3['adder_cx']/f_cx + gen(T3['unary']) + 2048*(0.02695+gen(3.246)) + gen(T3['fix'],0.052) + T3['fan']/f_cx + gen(T3['pp']) + gen(T3['oth'])
    print(f'r={r} ms: Toffoli x{f_tof:.2f}, CX x{f_cx:.2f}; T4 = {T4:,.0f} s/LA (S4 x{199071.8/T4:.1f}) -> {T4*NLA/D:,.0f} d = {T4*NLA/D/97:,.0f}x 97 d; product S1-S4 x{10936445.3/T4:,.0f}')
