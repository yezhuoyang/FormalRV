import math, json
N=lambda n,k: n+(n-k)//2
print('== paper Table space_breakdown (main.tex:602-622) reproduced from codes')
mem_med,mem_lg=N(4350,1224),N(5278,1480); bb=N(248,10); lpp=N(1122,148); surf=N(49,1)
res=5*bb+10*surf
opA=lambda m,p,f: m+p+f
Am_med,Am_lg=342+200,364+208; Ap_bb,Ap_lp=189+104,813+460; Af=39+20
print(' memory',mem_med,mem_lg,' proc',bb,lpp,' resource',res,' surface N',surf)
print(' operation', opA(Am_med,Ap_bb,Af),opA(Am_lg,Ap_bb,Af),opA(Am_med,Ap_lp,Af),opA(Am_lg,Ap_lp,Af))
for nm,m,p,o in [('SE med',mem_med,bb,opA(Am_med,Ap_bb,Af)),('SE lg',mem_lg,bb,opA(Am_lg,Ap_bb,Af)),('BAL med',mem_med,lpp,opA(Am_med,Ap_lp,Af)),('BAL lg',mem_lg,lpp,opA(Am_lg,Ap_lp,Af))]:
    print(' ',nm,m+p+res+o)
print(' both bases instead of one (n + (n-k)):')
N2=lambda n,k: n+(n-k)
for nm,(mn,mk),(pn,pk),o2 in [('SE med',(4350,1224),(248,10),342+200+143+189+104+86+39+40),('SE lg',(5278,1480),(248,10),364+208+157+189+104+86+39+40),('BAL lg',(5278,1480),(1122,148),364+208+157+813+460+357+39+40)]:
    print(' ',nm, N2(mn,mk)+N2(pn,pk)+5*N2(248,10)+10*(49+48)+o2)
print('== time-efficient model (main.tex:774-780)')
P,r=1160,0.30; n=2048
L=3*n+0.002*n*11+(n-22); 
proc=N(math.ceil(L/r),round(L)); fb=N(math.ceil(P/r),P); fac=5*fb; sc=(P//2)*surf; freed=sc+2*fb
for g in (1,2,3):
    op=math.ceil(g*6*P/r); print(f' gamma={g} L={L:.0f} proc={proc} factory={fac} surface={sc} op={op} freed={freed} total={proc+fac+sc+max(0,op-freed)}')
print(' paper: 98k / 102k / 130k  => implied op unit g=28k/gamma, freed F=52k, base B=98k')
print(' 6P/0.25 =',6*P/0.25,'; N-footprint of 6P/r =',N(math.ceil(6*P/r),6*P))
print('== our peak decomposition (qclaInitG trip, CainXu2026Kernel.sysprog/qclaInitG.sysprog)')
blk,anc=5278,3822
per=15834+3*(2*(anc+anc+91)+1+48)
print(' per Toffoli',per,'; x1160 =',1160*per)
for nb,name,peak in [(13,'pk19_m12',72491860),(23,'pk20_m1234',72582860)]:
    tot=nb*blk+nb*anc+1160*per; print(' ',name,'model',tot,'vm',peak,'match',tot==peak)
comp={'data blocks (23 x 5278)':23*blk,'idle-block check ancillas (23 x 3822)':23*anc,'CCZ outputs (1160 x 3 LP24 blocks)':1160*15834,
'data-block check ancillas per trip (1160 x 3 x 2 x 3822)':1160*6*anc,'magic-block check ancillas (1160 x 3 x 2 x 3822)':1160*6*anc,'cat/helper (1160 x 3 x (2x91+49))':1160*3*231}
T=sum(comp.values())
for k,v in comp.items(): print(f'  {v:>11,d} {100*v/T:6.2f}%  {k}')
print('  total',T)
print('== service identities')
print(' decoders', 1160*6+23, ' gates',1160*(12*2730+198)+23*2730,' classical',1160*(12*3822+558)+23*3822,' ancillabw',1160*12*3822+23*3822,' routing',1160*1239)
print('== excess factors')
vm=dict(qubits=72582860,gates=38294070,decoders=6983,cls=53937426,route=1437240,anc=53290146)
print(' vs declared 1e6 bandwidths: cls x%.1f anc x%.1f route x%.2f'%(vm['cls']/1e6,vm['anc']/1e6,vm['route']/1e6))
print(' vs 102k atoms: qubits x%.0f ; data only 121394/102000 = %.2f ; gates vs 51k pairs x%.0f'%(vm['qubits']/102000,121394/102000,vm['gates']/51000))
print(' de-rounded rates: ancilla %.0f qubits/us (reset 100us), classical %.0f bits/us (measure 400us)'%(vm['anc']/100, vm['cls']/400))
print('== time-averaged qubits', 155955684172934172/186888087444)
print('== peak vs P (per-trip 62391, base 23x9100):')
for p in (1,10,100,580,1160): print('  P=%d peak=%d  (x%.1f of 102k)'%(p,23*9100+p*per,(23*9100+p*per)/102000))
print('  no round overlap: per trip',15834+3*(anc+anc+91+49),' P=1160 ->',23*9100+1160*(15834+3*(2*anc+91+49)))
print('== lookup phase (pk19_m12 measure): unaryQROMSegCohTop 167021 + data 68614 =',167021+68614)
print('== paper-footprint of our layouts: 13 blocks',13*7177,' 23 blocks',23*7177,'; both bases',13*9100,23*9100)
print('== factory: paper per CCZ atoms (TE) =',(fac+sc)/1160,' ; bb18 factory 2565/10 =',2565/10,'; ours output per CCZ 15834 vs paper 3 blocks for all P =',3*fb)
