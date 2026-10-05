"""Attribution ladder 97 d -> compiled 6.41e7 d (CainXu2026, RSA-2048 proved point).
COMPILED inputs are the listing's declared spans (attribution_eval.out, attribution_tight.out,
attribution_ladders.out, runtime_breakdown_at_paper_point.txt).  Everything else is MODEL."""
D=86400.0
NLA=2*606*418                      # numMults*2*numWinMul (paper_point.inputs l.21-22; listing loops)
T_prog_d=64133806.170              # runtime_at_paper_point.txt l.8
T_modexp_d=64127062.0557
T_LA=10936445.279295               # cxLaAt declared span, s
W,A=2048,1024
c_cx=1.576424; c_flip=3.178816; c_tof=7.030869; c_addr=17.548947; c_hx=7.317332
FO=W*A*c_cx; UT=(A-1)*c_addr; PF=6666460.332; HX=14985.896
UL=6683662.161108; ULo=UL-PF-HX
AD=928798.454398; AD_pack=159016.7; AD_par=610.9
LU=3323953.317229
other=T_LA-LU-UL-AD
print(f'NLA={NLA}; allowance per LA = {97*D/NLA:.3f} s (504,192 -> {97*D/504192:.3f} s)')
print(f'check FO+UT={FO+UT:,.1f} vs lookup {LU:,.1f}; other={other:,.1f} s')
nonmod=T_prog_d-T_modexp_d
print(f'non-modexp {nonmod:,.1f} d = {100*nonmod/T_prog_d:.4f} %')
print('\n== additive shares of the compiled program (COMPILED)')
for name,v in [('fan-out per word bit (FO)',FO),('unary iteration (UT)',UT),('phase fix-up per word bit (PF)',PF),
               ('word X-readout loop (HX)',HX),('unlookup power products etc.',ULo),
               ('adder, packed serial',AD_pack),('adder, trip-pitch slack',AD-AD_pack),('LA other (copyWindowTo)',other)]:
    print(f'  {name:34s} {v:16,.1f} s/LA  {v*NLA/D:16,.0f} d  {100*v*NLA/D/T_prog_d:7.3f} %')
print(f'  {"coset prep x2 + IQFT + rest":34s} {"":16s}  {nonmod:16,.0f} d  {100*nonmod/T_prog_d:7.4f} %')
print('\n== sequential removal of OURS items (MODEL; order fixed)')
cur=T_LA; rows=[]
def step(label, new, owner):
    global cur
    f=cur/new; rows.append((label,cur,new,f,owner)); print(f'  {label:58s} {cur:14,.1f} -> {new:14,.1f} s/LA  x{f:9.2f}  {owner}  [{new*NLA/D:,.0f} d]'); cur=new
step('S1 fuse-fanout: 1 fused CX per address (1.576 s each)', cur-FO+A*c_cx, 'OURS compiler')
step('S2 one phase flip per address, not per word bit', cur-PF+A*c_flip, 'OURS .prog')
step('S3 adder trips packed (no max-trip pitch)', cur-AD+AD_pack, 'OURS compiler')
s123=cur
for f4,lab in [(21,'low'),(25,'mid'),(31,'high')]:
    print(f'  S4 per-merge lowering (round 31.6 ms -> {31.59/f4:.2f} ms): x{f4} ({lab}) -> {s123/f4:,.0f} s/LA = {s123/f4*NLA/D:,.0f} d')
step('S4 PPM round 31.6 ms -> 1.25 ms (parallel/cat ladder, no max-weight case)', cur/25.0, 'OURS lowering (on LP24 weights)')
ours_removed=cur
print(f'  OURS-removed (AUTHOR premises NOT granted): {ours_removed:,.0f} s/LA -> {ours_removed*NLA/D:,.0f} d (range {s123/31*NLA/D:,.0f}-{s123/21*NLA/D:,.0f} d)')
# fuse-fanout upper: fused product operator weight up to 2 blocks -> ladder ~4.25x longer
fo_hi=A*(c_cx+4*0.7585*2)  # crude upper: two merges at 4x ladder length
print(f'  S1 upper (fused-fan ladder up to 4x longer): fan-out {fo_hi:,.0f} s/LA instead of {A*c_cx:,.0f}')
# non-modexp under the same fixes (MODEL)
coset_fixed = 2*(38*AD_pack/25)       # cm=38 controlled constant additions per coset prep, at the fixed adder
iqft_semis = 3029*380*6.0/25          # ~3029 rotations, <=412 steps of 4.9-7.2 s compiled, /25
print(f'  coset prep as cm additions: {coset_fixed/D:,.1f} d; semiclassical IQFT: {iqft_semis/D:,.1f} d; coherent IQFT compiled /25: {4425.8/25:,.0f} d')
print('\n== AUTHOR / OPEN premises granted (MODEL), per LA, tau_s units')
for tau,lab in [(0.01333,'paper tau_s = 13.33 ms (2d/3 rounds of 1 ms)'),(0.024*1.25,'ours after S4: 24 rounds x 1.25 ms')]:
    adder = (86*3 + 4*2)*tau                     # 86 CCZ layers (3 tau each, fix-ups in 2 parallel layers), 4 CX layers
    fact  = (20758+1023)/1160*0.240              # factory batches if not hidden (paper: 240 ms per batch of 1160)
    lookup_lo = (A-1)*1*tau + A*1*tau            # 1 tau per lookup Toffoli + 1 tau per fused fan-out
    lookup_hi = (A-1)*4*tau + A*1*tau            # paper's own rule main.tex:680: 4 tau per Toffoli + 1 per CNOT
    unlookup = (1 + 32 + 2*31*3)*tau             # X readout layer, 32 CZ layers, 2x31 power-product Toffolis
    lo=adder+lookup_lo+unlookup; hi=adder+fact+lookup_hi+unlookup
    print(f'  {lab}: adder {adder:.2f} s, factory {fact:.2f} s, lookup {lookup_lo:.1f}-{lookup_hi:.1f} s, unlookup {unlookup:.2f} s => {lo:.1f}-{hi:.1f} s/LA = {lo*NLA/D:,.0f}-{hi*NLA/D:,.0f} d = {lo*NLA/D/97:.2f}-{hi*NLA/D/97:.2f} x 97 d')
print('\n== per-merge factor decomposition (COMPILED constants)')
zz=24*(30.641+0.951); xx=24*(29.721+0.951)
print(f'  ZZ merge {zz:.1f} ms, XX merge {xx:.1f} ms; paper tau_s 13.33 ms -> x{zz/13.333:.1f}')
print(f'  rounds 24/13.33 = {24/13.333:.2f} (= 24/20 {24/20:.2f} x 20/13.33 {20/13.333:.2f})')
print(f'  round 31.59 ms vs 1 ms = {31.592:.1f}; max-weight charging Z {(30.641+0.951)/(14.190+0.951):.2f}, X {(29.721+0.951)/(8.827+0.951):.2f}')
print(f'  mean-weight round Z {14.190+0.951:.2f} ms -> residual serial-ladder factor {(14.190+0.951)/1.0:.1f}')
print(f'  Toffoli {c_tof:.3f} s = 3 merges {3*0.7623:.3f} s + 3 serial CZ fix-ups {c_tof-3*0.7623:.3f} s; vs 3 merges: x{c_tof/(3*0.7623):.2f}; expected if fix-ups only when needed: {3*0.7623+1.5*1.5747:.2f} s')
print(f'  adder: declared/packed {AD/AD_pack:.2f}; packed/parallel-layers {AD_pack/AD_par:.0f}; Toffolis 20,758 in 86 layers')
print('\n== top-down product check')
prod=1
for r in rows: prod*=r[3]
print(f'  product of S1..S4 = {prod:,.0f}; compiled/ours_removed = {T_LA/ours_removed:,.0f}')
print(f'  total ratio compiled/97 d = {T_prog_d/97:,.0f}; ours_removed/97 = {ours_removed*NLA/D/97:,.0f}')
