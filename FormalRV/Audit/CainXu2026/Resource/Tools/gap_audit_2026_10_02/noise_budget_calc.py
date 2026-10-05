import math, json
ln09 = -math.log(0.9)
def PL24(p): return 1e-11*(p/1e-3)**12      # paper: lp24 ~1e-11 @0.1%, fit y=a x^(d/2), d<=24
def PL20(p): return 1e-10*(p/1e-3)**10      # paper: lp20 <~1e-10 @0.1%
day=86400.0; cyc=1e-3
print("== A. paper's own formula n_Toff = ln(0.9)/[tau ln(1-P_L)], tau=19*2d/3, d=20")
tau=19*40/3
for name,PL,p in [("lp24",PL24,0.00093),("lp24",PL24,0.00075),("lp24",PL24,0.00065),("lp20",PL20,0.00070),("lp20",PL20,0.00055),("lp20",PL20,0.00048),("lp24",PL24,0.001),("lp20",PL20,0.001)]:
    print(f"  {name} p={p*100:.3f}%  P_L={PL(p):.3g}  n_Toff(90%)={ln09/(tau*PL(p)):.3g}")
print("== B. paper configurations at p=0.1% (memory block only, as the paper budgets)")
cfg=[("RSA balanced (Gidney25 6.5e9 Toff, 10 tau_s, d=20, lp24)",6.5e9,10*40/3,PL24,12),
     ("RSA space-eff (6.5e9, 43 tau_s, d=20 as the paper's 4.3e4 d implies, lp24)",6.5e9,43*40/3,PL24,12),
     ("ECC(1) balanced (9.0e7, 19 tau_s, lp20 mem)",9.0e7,19*40/3,PL20,10),
     ("ECC(1) space-eff (9.0e7, 72 tau_s, lp20 mem)",9.0e7,72*40/3,PL20,10),
     ("ECC(2) balanced (7.0e7, 19 tau_s, lp24 mem)",7.0e7,19*40/3,PL24,12)]
for n,T,tau,PL,h in cfg:
    cycles=T*tau; exp=cycles*PL(1e-3)
    need=ln09/cycles; pneed=1e-3*(need/PL(1e-3))**(1/h)
    print(f"  {n}: cycles={cycles:.3g} days={cycles*cyc/day:.3g} E[mem fail]@0.1%={exp:.3g} success={math.exp(-exp):.3g}; 90% needs P_L<={need:.3g} -> p<={pneed*100:.4f}%")
print("== C. terms the 90% budget omits (paper's own rates, p=0.1%), RSA balanced")
cycles=6.5e9*10*40/3
terms={"memory lp24 (budgeted)":cycles*1e-11,
       "processor lp20[[1122,148]] idle <~1e-11/cycle":cycles*1e-11,
       "processor under surgery, 'within an order of magnitude' (x10 of 1e-11)":cycles*1e-10,
       "5 bb18 factory blocks <~1e-11 each":cycles*5e-11,
       "CCZ states 6.5e9 x 1e-10":6.5e9*1e-10}
for k,v in terms.items(): print(f"  {k}: {v:.3g}")
print("  per shot (Gidney25: 6.5e9 is expected over 9.2 shots): memory-only E[fail]/shot=",cycles*1e-11/9.2, "CCZ/shot=",6.5e9*1e-10/9.2)
print("  CCZ rate needed for 6.5e9*mu<=0.05:",0.05/6.5e9," -> p_T<=",math.sqrt(0.05/6.5e9/28)/2)
print("  ECC CCZ term 9e7*1e-10 =",9e7*1e-10)
print("== D. time-efficient RSA-2048 (97 d, 102,000 qubits, 5.3e9 Toff (Fig.3b), d taken 20); no budget in paper")
cyc97=97*day/cyc
print(f"  cycles={cyc97:.3g}")
print(f"  CCZ: 5.3e9*1e-10={5.3e9*1e-10:.3g} -> exp(-)= {math.exp(-0.53):.3g}")
for lab,k,rate in [("6144 logical in lp24-like blocks (1480/block)",6144/1480,1e-11),("6144+2026 CLA ancilla logical, lp24-like",8170/1480,1e-11),("6144 logical in d=20 blocks (1224/block, 1e-10)",6144/1224,1e-10),("whole 102,000-qubit machine in lp24 footprints (7177 q/block)",102000/7177,1e-11),("whole machine at d=20 rate (5913 q/block,1e-10)",102000/5913,1e-10)]:
    print(f"  {lab}: blocks={k:.2f} E[fail]={k*cyc97*rate:.3g}")
print("== E. OUR compiled kernel (pk20_m1234, count-only VM) x 504,192")
K=504192; rt=186888087444; qall=155955684172934172; qblk=126187198805078580; rnd=1.01e6; nb=5278
V=qblk/(nb*rnd)*K; Vall=qall/(nb*rnd)*K; M=366828*K; Q=21743*K; R=8823786*K
Vdata=121394/nb*(rt/rnd)*K
print(f"  runtime={rt*K/1e9/day:.1f} d = {rt*K/1e9/day/97:.2f} x 97 d; rounds/run={rt/rnd*K:.3g}")
print(f"  avg live qubits (all allocs)={qall/rt:.4g}; block-equivalents={qall/rt/nb:.1f}; data register blocks={121394/nb:.1f}")
print(f"  V(block allocs)={V:.4g}  V(all)={Vall:.4g}  V(data register only)={Vdata:.4g}  M={M:.4g}  Q_CCZ={Q:.4g} decoded_rounds={R:.4g}")
print(f"  at paper rates: V*1e-11={V*1e-11:.4g}; Vdata*1e-11={Vdata*1e-11:.4g}; Q*1e-10={Q*1e-10:.4g}")
for tgt in (0.1,0.01):
    print(f"  break-even L<={tgt} per term: eps<={tgt/V:.3g}, q<={tgt/M:.3g}, mu<={tgt/Q:.3g}; split in 3: eps<={tgt/3/V:.3g}, q<={tgt/3/M:.3g}, mu<={tgt/3/Q:.3g}")
    e=tgt/V; print(f"     p (lp24 fit) giving that eps: {1e-3*(e/1e-11)**(1/12)*100:.4f}%  ; data-register-only eps<={tgt/Vdata:.3g} -> p={1e-3*(tgt/Vdata/1e-11)**(1/12)*100:.4f}%")
print("== F. sensitivity: P_L vs p (paper fits) and budget multiples")
for p in (2e-3,1.5e-3,1e-3,9.3e-4,7.5e-4,6.5e-4,5e-4,3e-4):
    print(f"  p={p*100:.3f}%: lp24 {PL24(p):.3g}  lp20 {PL20(p):.3g} | RSA balanced E[fail]={cycles*PL24(p):.3g} | paper 97d x14.2 blocks={14.2*cyc97*PL24(p):.3g} | ours V*eps={V*PL24(p):.3g}")
print("  runtime factor f at fixed space -> p must drop by f^(1/12) (lp24) / f^(1/10) (lp20):")
for f in (2,11.2,27.8,100): print(f"   f={f}: lp24 x{f**(-1/12):.3f}, lp20 x{f**(-1/10):.3f}")
print("  extrapolation fragility: anchor point lp24 at p~0.25%, ~6e-7 (error bar ~2e-7..1.5e-6); slope d/2 with d only an upper bound")
for d in (24,22,20,18,16):
    for y in (2e-7,6e-7,1.5e-6):
        print(f"   d_eff={d} anchor={y:g}: P_L(0.1%)={y*(0.001/0.0025)**(d/2):.3g}",end=";")
    print()
print("  LP seed bound d<=min((r+1)!,(n+1)!) = ",min(math.factorial(4),math.factorial(8))," for 3x7; 3x5:",min(math.factorial(4),math.factorial(6)))
print("  cycle time: paper noise model has no idle/time-dependent channel, so P_L per cycle is cycle-time independent; error count ~ number of cycles only")
print("  CCZ: p_CCZ=28(2 p_T)^2; p_T: 1e-6 ->",28*(2e-6)**2,"; 3e-7 ->",28*(6e-7)**2,"; 3e-6 ->",28*(6e-6)**2, "; 1e-5 ->",28*(2e-5)**2)
for pT in (3e-7,1e-6,3e-6,1e-5):
    mu=28*(2*pT)**2; print(f"   p_T={pT:g}: mu={mu:.3g}; RSA balanced 6.5e9 -> {6.5e9*mu:.3g}; TE 5.3e9 -> {5.3e9*mu:.3g}; ours 1.096e10 -> {Q*mu:.3g}; ECC 9e7 -> {9e7*mu:.3g}")
