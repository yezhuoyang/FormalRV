"""time_gap: independent re-derivation (paper side). No repo files read."""
import math
n=2048; d=20; cyc=1e-3; tau=2*d/3*cyc; P=1160; batch=8*15*2*cyc   # 240 ms
ne=3*(n//2-1)-40   # GE2019 n_e = 1.5n + O(1): 3029
print('tau_s',tau,'n_e',ne)
# counts
K_ge=2*n*ne/25*1025/1024
print('GE2019 LookupAdditionCount (leading term) =',round(K_ge), ' audit K=606*416*2 =',606*416*2, 'ratio',606*416*2/K_ge)
print('ceil(n_e/5)=',math.ceil(ne/5), ' (2048+29+..)/5: bits 2077 -> ceil(2077/5)=',math.ceil(2077/5))
budget=97*86400/504192
print('97 d / 504192 = %.3f s'%budget, '; with 96.5..97.5 d: %.2f..%.2f'%(96.5*86400/504192,97.5*86400/504192))
# GE2019 Toffolis
tof=0.3*n**3+0.0005*n**3*math.log2(n)
print('GE2019 Toffolis 0.3n^3+0.0005 n^3 lg n = %.3e (abstract: 2.7e9)'%tof)
for T in (tof,2.7e9):
    for tt in (25,10,13):
        days=T*tt*tau/86400
        print('  serial baseline %.2e Toff x %d tau_s = %.0f d -> speedup needed for 97 d: %.1f'%(T,tt,days,days/97))
# ripple times paper
rip_u=25*n*tau; rip_c=30*n*tau
print('ripple uncontrolled 25n tau_s = %.1f s; controlled 2*15n tau_s = %.1f s'%(rip_u,rip_c))
# Draper CLA layers (in-place), Toffoli counts per layer
def w(x): return bin(x).count('1')
def lg(x): return int(math.floor(math.log2(x)))
def out_of_place_layers(m):
    L=lg(m)
    Pr=[m//2**t-1 for t in range(1,L)]
    Gr=[m//2**t for t in range(1,L+1)]
    Cr=[(m-2**(t-1))//2**t for t in range(L,0,-1)]
    Pinv=list(reversed(Pr))
    return [m]+Pr+Gr+Cr+Pinv   # initial g[i] layer of m Toffolis
oop=out_of_place_layers(n)
print('out-of-place: layers',len(oop),'Toffolis',sum(oop),' Draper formula 5n-3w(n)-3lg n-1 =',5*n-3*w(n)-3*lg(n)-1)
inp=out_of_place_layers(n)+out_of_place_layers(n-1)
print('in-place (2 passes): layers',len(inp),'Toffolis',sum(inp),' Draper formula 10n-3w(n)-3w(n-1)-3lg n-3lg(n-1)-7 =',10*n-3*w(n)-3*w(n-1)-3*lg(n)-3*lg(n-1)-7)
def cla_time(layers, depth_layers, serial_factory=True):
    nb=math.ceil(sum(layers)/P)
    steps=sum(math.ceil(k/P) for k in layers if k>0)
    return nb, steps
for name,layers in (('out-of-place',oop),('in-place',inp)):
    nb,steps=cla_time(layers,None)
    tot=sum(layers)
    for depth in (44, len(layers)):
        extra=steps-len([k for k in layers if k>0])
        t_layers=(depth+extra)*3*tau
        tA=nb*batch+t_layers          # factory serial with consumption
        tB=max(nb*batch,t_layers)     # perfectly pipelined
        print(f'{name}: {tot} Toffolis, {nb} batches, depth {depth}(+{extra} split steps): serial-factory {tA:.2f} s (speedup u {rip_u/tA:.0f}, c {rip_c/tA:.0f}, avg {(rip_u+rip_c)/2/tA:.0f}); pipelined {tB:.2f} s (avg speedup {(rip_u+rip_c)/2/tB:.0f})')
# implied paper per-step model: per-lookup-add budget split (GE2019 Toffolis per lookup-add)
per=2*n+n*38/1024+2**10
print('GE2019 Toffolis per lookup-add ~ 2n + n gpad/gsep + 2^10 = %.0f ; x25 tau_s = %.0f s serial; /16.62 = speedup %.0f'%(per,per*25*tau,per*25*tau/budget))
print('lookup share of paper budget: 1024/%.0f x 16.62 = %.2f s = %.2f tau_s per lookup Toffoli'%(per,1024/per*budget,1024/per*budget/1024/tau))
# floors
seq=2**10-1
unl=2*32*tau
for nm,cnt in (('in-place Draper',sum(inp)),('out-of-place Draper',sum(oop))):
    fac=(math.ceil(cnt/P)-1)*batch
    lay=44*3*tau if nm.startswith('in') else 22*3*tau
    g=seq*tau+unl+fac
    o=2*seq*tau+unl+fac
    print(f'[{nm}] generous floor {g:.2f} s = {g/budget:.2f}x ({g*504192/86400:.0f} d); paper-accounting floor {o:.2f} s = {o/budget:.2f}x ({o*504192/86400:.0f} d); adding the adder layer time 3tau_s x 4lg n ({lay:.2f} s): {g+lay:.2f} s = {(g+lay)/budget:.2f}x, {o+lay:.2f} s = {(o+lay)/budget:.2f}x')
print('lookup alone, 1023 x 1 tau_s = %.2f s (%.2fx budget share of whole 16.62)'%(seq*tau,seq*tau/budget))
