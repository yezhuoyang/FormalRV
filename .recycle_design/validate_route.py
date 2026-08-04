"""
PROOF-ROUTE de-risk (user directive: numeric-test the idea before building).
Confirm the per-stage cross-wire decomposition: the RECYCLED object (reuse wire 0, record to rec k) has the
SAME per-slice record-marginal as the DISTINCT-WIRE semiclassical countdown (each stage k processes its OWN
wire 1+k directly, no reuse) -- i.e. "reuse+record = fresh distinct wire", stage by stage.
If this holds, the induction route is: recycled == distinct-wire (per-stage cross-wire lemma), and distinct-wire
== coherentCountdownAt via the CLOSED h2foldAt.  Entangled work register (the EH-weld case).
"""
import numpy as np, math
from collections import defaultdict
def kl(ops):
    r=np.array([[1]],dtype=complex)
    for o in ops: r=np.kron(r,o)
    return r
I2=np.eye(2,dtype=complex); H=np.array([[1,1],[1,-1]],dtype=complex)/np.sqrt(2)
X=np.array([[0,1],[1,0]],dtype=complex); P0=np.array([[1,0],[0,0]],dtype=complex); P1=np.array([[0,0],[0,1]],dtype=complex)
def op1(nw,w,g):
    o=[I2]*nw; o[w]=g; return kl(o)
def Hk(nw,k): return op1(nw,k,H)
def Xk(nw,k): return op1(nw,k,X)
def pj(nw,k,b): return op1(nw,k,P0 if b==0 else P1)
def CN(nw,c,t):
    N=2**nw; M=np.zeros((N,N),dtype=complex)
    for s in range(N):
        bc=(s>>(nw-1-c))&1; M[s^((bc)<<(nw-1-t)),s]=1
    return M
def cRz(nw,c,t,th):
    N=2**nw; M=np.eye(N,dtype=complex)
    for s in range(N):
        if ((s>>(nw-1-c))&1)==1 and ((s>>(nw-1-t))&1)==1: M[s,s]=np.exp(1j*th)
    return M
def ang(base,k,jc): return -(math.pi/(2.0**(jc-(base+k))))
def pkmat(nw,ctrl,k,phi,T):
    N=2**nw; M=np.eye(N,dtype=complex)
    for s in range(N):
        if ((s>>(nw-1-ctrl))&1)==1:
            m=s&((1<<T)-1); M[s,s]=np.exp(2j*np.pi*(2**k)*phi[m])
    return M
rng=np.random.default_rng(4242)

def recycled(w,T,phi,rw):
    """reuse wire 0; rec k = 1+k; work = [1+w,1+w+T). record-marginal = ptrace wire0."""
    nw=1+w+T; rec=lambda j:1+j
    rho=P0.copy()
    for _ in range(w): rho=np.kron(rho,P0)
    rho=np.kron(rho,rw)
    for k in range(w-1,-1,-1):
        recCrz=np.eye(2**nw,dtype=complex)
        for jc in range(k+1,w): recCrz=cRz(nw,rec(jc),0,ang(0,k,jc))@recCrz
        S=(Hk(nw,0)@recCrz)@pkmat(nw,0,k,phi,T)@Hk(nw,0)
        rho=S@rho@S.conj().T
        U=Xk(nw,0)@CN(nw,0,rec(k))
        rho=U@(pj(nw,0,1)@rho@pj(nw,0,1).conj().T)@U.conj().T + pj(nw,0,0)@rho@pj(nw,0,0).conj().T
    # ptrace wire 0
    M=w+T; out=np.zeros((2**M,2**M),dtype=complex)
    for a in range(2**M):
        for b in range(2**M): out[a,b]=rho[a,b]+rho[2**M+a,2**M+b]
    return np.real(np.diag(out))

def distinct(w,T,phi,rw):
    """NO reuse; stage k processes wire (1+k) directly (semiclassical, base 1); wire 0 unused |0> spectator; ptrace wire0."""
    nw=1+w+T; rec=lambda j:1+j
    rho=P0.copy()
    for _ in range(w): rho=np.kron(rho,P0)
    rho=np.kron(rho,rw)
    for k in range(w-1,-1,-1):
        tgt=1+k
        crz=np.eye(2**nw,dtype=complex)
        for jc in range(k+1,w): crz=cRz(nw,rec(jc),tgt,ang(0,k,jc))@crz   # controls rec jc, target 1+k
        S=(Hk(nw,tgt)@crz)@pkmat(nw,tgt,k,phi,T)@Hk(nw,tgt)               # pk on wire (1+k) [relocated]
        rho=S@rho@S.conj().T
        # measure wire (1+k) (decohere; no reset, no copy -- it IS the record)
        rho=pj(nw,tgt,0)@rho@pj(nw,tgt,0).conj().T + pj(nw,tgt,1)@rho@pj(nw,tgt,1).conj().T
    M=w+T; out=np.zeros((2**M,2**M),dtype=complex)
    for a in range(2**M):
        for b in range(2**M): out[a,b]=rho[a,b]+rho[2**M+a,2**M+b]
    return np.real(np.diag(out))

print("=== PROOF-ROUTE: recycled (reuse wire0+record) vs distinct-wire (semiclassical, own wire) per-slice ===")
worst=0.0
for (w,T) in [(2,1),(3,1),(2,2),(3,2),(4,1)]:
    wt=0.0
    for tr in range(5):
        phi=rng.uniform(0,1,size=1<<T); cw=rng.standard_normal(1<<T)+1j*rng.standard_normal(1<<T); cw/=np.linalg.norm(cw)
        rw=np.outer(cw,cw.conj())
        wt=max(wt, np.max(np.abs(recycled(w,T,phi,rw)-distinct(w,T,phi,rw))))
    print(f"  w={w} T={T}: worst|recycled - distinct-wire| per-slice = {wt:.3e}")
    worst=max(worst,wt)
print(f"\nWORST: {worst:.3e}  =>  {'ROUTE CONFIRMED (recycled == distinct-wire; per-stage cross-wire lemma is sound)' if worst<1e-9 else 'ROUTE FAILS'}")
