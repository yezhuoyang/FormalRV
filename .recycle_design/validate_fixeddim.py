"""
Version C: the FAITHFUL object in the EXACT fixed-dim DENSITY-CHANNEL + ptrace form the Lean uses
(mirrors .autoresearch/full_bridge_check.py's recCohCountdown, but with the CORRECTED faithful stage).
Goal: confirm the record-marginal (trace reused wire 0 AND work) diagonal == coherent control diagonal,
in the same density/ptrace bookkeeping that RecycledTwoRegCapstone.lean uses.  Locks Lean conventions.

Layout (wire 0 outermost/MSB):  wire 0 = reused control ; wires [1,1+w) = records (rec k = 1+k) ;
                                 wires [1+w, 1+w+T) = work register.
FALSE object had recCohStageMat = H0 @ crzFold(target 0)   applied to |0><0|_0  (no phase-kick, crz on |0>).
FAITHFUL stage S_k = H0 @ crzFoldFeedforward(ctrl rec, tgt 0) @ phasekick_k(work->0) @ H0.
"""
import numpy as np, math
from collections import defaultdict

def kron_list(ops):
    r=np.array([[1]],dtype=complex)
    for o in ops: r=np.kron(r,o)
    return r
I2=np.eye(2,dtype=complex); H=np.array([[1,1],[1,-1]],dtype=complex)/np.sqrt(2)
X=np.array([[0,1],[1,0]],dtype=complex); P0=np.array([[1,0],[0,0]],dtype=complex); P1=np.array([[0,0],[0,1]],dtype=complex)
def op1(nw,w,g):
    ops=[I2]*nw; ops[w]=g; return kron_list(ops)
def Hk(nw,k): return op1(nw,k,H)
def Xk(nw,k): return op1(nw,k,X)
def projk(nw,k,b): return op1(nw,k,P0 if b==0 else P1)
def CNOT(nw,c,t):
    Nn=2**nw; M=np.zeros((Nn,Nn),dtype=complex)
    for s in range(Nn):
        bc=(s>>(nw-1-c))&1; d=s^((bc)<<(nw-1-t)); M[d,s]=1
    return M
def cphase(nw,c,t,theta):
    Nn=2**nw; M=np.eye(Nn,dtype=complex)
    for s in range(Nn):
        if ((s>>(nw-1-c))&1)==1 and ((s>>(nw-1-t))&1)==1: M[s,s]=np.exp(1j*theta)
    return M
def ladderAngle(base,k,jc): return -(math.pi/(2.0**(jc-(base+k))))
rng=np.random.default_rng(99)

def faithful_stage(nw, w, T, k, phi):
    """S_k on nw=1+w+T wires. reused=0, rec jc = 1+jc, work wires = [1+w, 1+w+T)."""
    S = Hk(nw,0)                                   # trailing H (leftmost = applied last)
    for jc in range(k+1, w):                        # feed-forward: ctrl rec(1+jc), tgt reused 0
        S = S @ cphase(nw, 1+jc, 0, ladderAngle(0,k,jc))
    # phase-kick controlled-U^{2^k} from work register onto reused=1 : diag phase exp(2pi i 2^k phi_m) on reused=1 (x) work=m
    Nn=2**nw; PK=np.eye(Nn,dtype=complex)
    for s in range(Nn):
        if ((s>>(nw-1-0))&1)==1:
            m = s & ((1<<T)-1)                      # work = low T bits
            PK[s,s]=np.exp(2j*np.pi*(2**k)*phi[m])
    S = S @ PK
    S = S @ Hk(nw,0)                                # prep H (|0>->|+>), applied FIRST (rightmost)
    return S

def record_channel(nw, k, rho):
    rk=1+k; U=Xk(nw,0)@CNOT(nw,0,rk)
    return U@(projk(nw,0,1)@rho@projk(nw,0,1).conj().T)@U.conj().T + projk(nw,0,0)@rho@projk(nw,0,0).conj().T

def recycled_marginal(w, T, phi, rho_work):
    nw=1+w+T
    # input: |0><0|_0 (x) |0..0><0..0|_records (x) rho_work
    rho = kron_list([P0])
    for _ in range(w): rho=np.kron(rho,P0)
    rho=np.kron(rho, rho_work)
    for k in range(w-1,-1,-1):
        S=faithful_stage(nw,w,T,k,phi)
        rho=record_channel(nw,k,S@rho@S.conj().T)
    # record-marginal: trace out reused wire 0 and the T work wires -> w-qubit density on records
    dist=np.zeros(1<<w)
    for s in range(2**nw):
        # decompose s into (reused, record bits, work)
        reused=(s>>(nw-1))&1
        recbits=[(s>>(nw-1-(1+j)))&1 for j in range(w)]    # record j
        # diagonal element rho[s,s] contributes to record key with record j -> position j
        key=sum(recbits[j]<<j for j in range(w))
        dist[key]+=rho[s,s].real
    return dist

def coherent_marginal(w,T,phi,cwork):
    n=w+T
    s=np.zeros(1<<n,dtype=complex)
    # controls |0>, work=|m>
    for m in range(1<<T): s[m]+=cwork[m]
    s=s.reshape([2]*n)
    for j in range(w): s=np.moveaxis(np.tensordot(H,s,axes=([1],[j])),0,j)
    s=s.reshape(-1)
    for idx in range(1<<n):
        for j in range(w):
            if (idx>>(n-1-j))&1:
                m=idx&((1<<T)-1); s[idx]*=np.exp(2j*np.pi*(2**j)*phi[m])
    ang={k:{jc:ladderAngle(0,k,jc) for jc in range(k+1,w)} for k in range(w)}
    s=s.reshape([2]*n)
    for k in range(w-1,-1,-1):
        s=s.reshape(-1)
        for jc in range(k+1,w):
            for idx in range(1<<n):
                if ((idx>>(n-1-k))&1)==1 and ((idx>>(n-1-jc))&1)==1: s[idx]*=np.exp(1j*ang[k][jc])
        s=s.reshape([2]*n); s=np.moveaxis(np.tensordot(H,s,axes=([1],[k])),0,k)
    s=s.reshape(-1)
    dist=np.zeros(1<<w)
    for idx in range(1<<n):
        cb=[(idx>>(n-1-j))&1 for j in range(w)]; dist[sum(cb[j]<<j for j in range(w))]+=abs(s[idx])**2
    return dist

print("=== FAITHFUL fixed-dim density-channel recycled record-marginal vs coherent (ptrace form) ===")
worst=0.0
for (w,T) in [(2,1),(3,1),(2,2),(3,2)]:
    wt=0.0
    for trial in range(5):
        phi=rng.uniform(0,1,size=1<<T)
        cw=rng.standard_normal(1<<T)+1j*rng.standard_normal(1<<T); cw/=np.linalg.norm(cw)
        rho_work=np.outer(cw,cw.conj())
        dr=recycled_marginal(w,T,phi,rho_work); dc=coherent_marginal(w,T,phi,cw)
        wt=max(wt,np.max(np.abs(dr-dc)))
    print(f"  w={w} T={T}: worst|recycled_marg - coherent| = {wt:.3e}  (sum rec={dr.sum():.4f} coh={dc.sum():.4f})")
    worst=max(worst,wt)
print(f"\nWORST: {worst:.3e}  => {'FAITHFUL (fixed-dim density/ptrace form matches)' if worst<1e-9 else 'MISMATCH'}")
