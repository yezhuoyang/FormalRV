import math
print("== (1) Gidney 2025 Toffoli split at n=2048 (tallies table, main.tex:1047-1068; costs :989-997; params logical-cost-table.tex)")
n,s,l,w1,w3,w4,f,m=2048,8,21,6,3,5,33,1280
lenm=m.bit_length(); W1=math.ceil(m/w1); W3=math.ceil(l/w3); W4=math.ceil(l/w4)
P=n*m/(l*w1)
def add(b): return b-1
def lk(a,full=False): return 2**a if full else 2**a-a-1
def ph(a): return math.sqrt(2**a)
for full in (False,True):
    rows=[("loop1",(P+1)*W1,l+lenm,w1,1,1,0),("loop2",P*lenm,l+lenm,0,2,0,0),("loop3s",P,l,2*w3,0,1,0),
          ("loop3b",P*(W3-2)*W3,l,w3,2,1,0),("loop4",P*W4,f,w4,1.5,2.5,1),("unloop3b",P*(W3-2)*2*W3,l,w3,2.5,1.5,1),
          ("unloop3c",P,l,2*w3,0,0,1),("unloop2",P*lenm,l+lenm,0,2,0,0)]
    A=L=Ph=0
    for nm,it,reg,ad,na,nl,nph in rows:
        A+=it*na*add(reg); L+=it*nl*(lk(ad,full) if ad else 0); Ph+=it*nph*(ph(ad) if ad else 0)
    tot=A+L+Ph
    print(f" lookup cost {'2^a' if full else '2^a-a-1'}: |P|={P:.0f} per-shot Toff={tot:.3e} x9.2={tot*9.2:.3e} (table 6.5e9) add={A/tot:.1%} lookup={L/tot:.1%} phaseup={Ph/tot:.1%}")
print(" loop1 alone: lookup share", lk(6)/(lk(6)+add(l+lenm)), " with 2^a:", 64/(64+31))

print("\n== (2) Cain-Xu tau_toff recomputed with the Gidney-2025 split instead of 50/50 (balanced 13/7, space-eff 25/71 tau_s)")
for share in (0.5,0.55,0.65):
    print(f" lookup share {share:.2f}: balanced {share*7+(1-share)*13:.1f} tau_s ; space-eff {share*71+(1-share)*25:.1f} tau_s ; CCZ multiplier space-eff (x5 lookups) {share*5+(1-share):.2f}")

print("\n== (3) small-machine cycle time vs machine spec (MODEL). CNOTs per cycle, balanced lp24 machine")
cn=dict(memory=3822*10, processor=(1122-148)*8, factory=5*(248-10)*6, surface=10*168, opzone=(208+157)*12+(460+357)*10+40*7)
C=sum(cn.values()); print(" CNOT/cycle:",cn," total",C)
def cyc(G,t2,tm,tr,passes,Lmin):
    L=max(Lmin, math.ceil(C/G)) if G else Lmin
    return passes*(tm+tr)+L*t2
print(" cycle (ms): rows = spec; cols G = parallel 2q gates per layer: 150,500,1000,2000,3400,inf")
specs=[("kernel machine 20/400/100us, two-basis ancillas",20,400,100,1,20),
       ("kernel machine, one-basis (paper atom count)",20,400,100,2,20),
       ("component machine 50/550/250us, two-basis",50,550,250,1,20),
       ("component machine, one-basis",50,550,250,2,20),
       ("today cadence 200us/layer, 500us ro+reset, one-basis",200,400,100,2,20)]
tab={}
for nm,t2,tm,tr,ps,Lm in specs:
    r=[cyc(G,t2,tm,tr,ps,Lm)/1000 for G in (150,500,1000,2000,3400,None)]
    tab[nm]=r; print(f"  {nm:55s}", " ".join(f"{x:8.2f}" for x in r))
print(" G needed for 20 layers:",math.ceil(C/20))

print("\n== (4) balanced RSA-2048 runtime sweep (MODEL): days = 6.5e9 * [PPM/Toff * R * t_cyc + react + factory]")
N=6.5e9
def days(ppm,R,tc_ms,react_ms=0,fact_cyc=0): return N*(ppm*R*tc_ms+react_ms+fact_cyc*tc_ms)/1000/86400
base=days(10,40/3,1.0); print(f" paper: {base:.0f} d")
rows=[("6 PPM per CCZ (adder 15, lookup 9 -> 12)",days(12,40/3,1)),
      ("R = d_p = 20 rounds",days(10,20,1)),
      ("R = 24 (memory d) ",days(10,24,1)),
      ("cycle 1.4 ms (one-basis, kernel primitives)",days(10,40/3,1.4)),
      ("cycle 2.075 ms (component machine, two-basis)",days(10,40/3,2.075)),
      ("cycle 4 ms",days(10,40/3,4)),
      ("serial factory +12 cycles/Toffoli",days(10,40/3,1,0,12)),
      ("reaction 1 ms per Toffoli",days(10,40/3,1,1)),
      ("reaction 10 ms per Toffoli",days(10,40/3,1,10)),
      ("reaction 10 ms per PPM",days(10,40/3,1,100)),
      ("combined moderate: 12 PPM, R=20, 1.4 ms, factory, 10 ms/Toffoli",days(12,20,1.4,10,12)),
      ("combined harsh: 12 PPM, R=24, 4 ms, factory, 10 ms/PPM",days(12,24,4,120,12))]
for nm,d in rows: print(f"  {nm:62s} {d:9.0f} d  x{d/base:.2f}  ({d/365.25:.0f} y)")
print(" per shot (9.2 shots): paper",base/9.2,"d")
print(" space-efficient: paper", N*43*40/3/1000/86400, " with 48:", N*48*40/3/1000/86400, " with tau_s=12 (bb18 d=18) & 48:", N*48*12/1000/86400)

print("\n== (5) spacetime volume, in qubit-cycles (paper text L164,179,232)")
def vol(q,days_,cyc_s): c=days_*86400/cyc_s; return c,q*c
for nm,q,d,cs,toff in [("CX space-eff RSA",11033,4.3e4,1e-3,6.5e9),("CX balanced RSA",13255,1.0e4,1e-3,6.5e9),("CX time-eff P=100",68000,870,1e-3,5.3e9),("CX time-eff P=1160",102000,97,1e-3,5.3e9),
                    ("Gidney 2025 (<1M, ~5 d @1us)",9.0e5,4.96,1e-6,6.5e9),("Pinnacle 98k, 1 month @1us",98000,30,1e-6,None),("Pinnacle 1.1M, 1 y @1ms",1.1e6,365,1e-3,None)]:
    c,v=vol(q,d,cs); print(f"  {nm:32s} cycles={c:.2e} qubit-cycles={v:.2e}"+(f" cycles/Toffoli={c/toff:.2f}" if toff else ""))
print("  CX time-eff with 1.1e10 Toffolis (in-place CLA): cycles/Toffoli", 97*86400e3/1.1e10, " CCZ/cycle needed", 1.1e10/(97*86400e3), " factory max CCZ/cycle (240-cycle batch of 1160)",1160/240)

print("\n== (6) factory Clifford noise vs p_CCZ (paper fits: bb18 10^15.65 p^9)")
pb=10**15.65*(1e-3)**9; pc=28*(2e-6)**2
print(f"  bb18 block/cycle {pb:.2e}; p_CCZ {pc:.2e}")
print(f"  5 blocks x 120 cycles per batch of 10: {5*120*pb:.2e} per batch = {5*120*pb/10:.2e} per CCZ = {5*120*pb/10/pc:.1f} x p_CCZ (upper bound: every block fault spoils one output undetected)")
for nm,tt in (("balanced",10*40/3),("space-eff",43*40/3/3)):
    hold=10*tt/2
    print(f"  storage {nm}: mean hold {hold:.0f} cycles x3 blocks -> {3*hold*pb/10:.2e} per CCZ = {3*hold*pb/10/pc:.1f} x p_CCZ")

print("\n== (7) ECC-256 title point (9,739 atoms): CCZ multiplier and runtimes")
for nm,kp,word in (("space-eff",10,7),("balanced",148,148-32)):
    r=math.ceil(256/word); print(f"  {nm}: lookup repeated x{r}; CCZ multiplier {0.9+0.1*r:.2f}; CCZ consumed {9e7*(0.9+0.1*r):.2e}; expected faulty CCZ {9e7*(0.9+0.1*r)*pc:.3f}")
print("  runtime space-eff", 9e7*72*40/3/1000/86400,"d; balanced",9e7*19*40/3/1000/86400,"d ; with tau_s=12 for bb18:", 9e7*72*12/1000/86400)
print("  unary lookup with 16 address bits = 65536 Toffolis; share 10% of 9e7 -> ", 0.1*9e7/65536, "lookups in the whole algorithm")
