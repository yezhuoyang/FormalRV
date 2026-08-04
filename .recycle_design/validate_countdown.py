"""
STEP-5 conclusion check: the FULL countdown recCountdownFaithful == distCountdownFaithful, GENERAL pkCore,
exact Lean-object mirror. Confirms the induction's conclusion (per-stage already proven; this is the composition
+ invariant threading). Reuses the stage builders' logic from validate_perstage.
"""
import numpy as np, math
rng=np.random.default_rng(555)
I2=np.eye(2,dtype=complex); H1=np.array([[1,1],[1,-1]],dtype=complex)/np.sqrt(2)
X=np.array([[0,1],[1,0]],dtype=complex); P0=np.array([[1,0],[0,0]],dtype=complex); P1=np.array([[0,0],[0,1]],dtype=complex)
def kl(ops):
    r=np.array([[1]],dtype=complex)
    for o in ops: r=np.kron(r,o)
    return r
def op1(nw,w,g):
    o=[I2]*nw; o[w]=g; return kl(o)
def Hk(nw,k): return op1(nw,k,H1)
def Xk(nw,k): return op1(nw,k,X)
def pjk(nw,k,b): return op1(nw,k,P0 if b==0 else P1)
def CNOT(nw,c,t):
    N=2**nw; M=np.zeros((N,N),dtype=complex)
    for s in range(N):
        bc=(s>>(nw-1-c))&1; M[s^((bc)<<(nw-1-t)),s]=1
    return M
def cRz(nw,c,t,th):
    N=2**nw; M=np.eye(N,dtype=complex)
    for s in range(N):
        if ((s>>(nw-1-c))&1)==1 and ((s>>(nw-1-t))&1)==1: M[s,s]=np.exp(1j*th)
    return M
def ladderAngle(base,k,jc): return -(math.pi/(2.0**(jc-(base+k))))
def angCanon(k,j): return ladderAngle(1,k,1+j)
def rand_unitary(dim):
    A=rng.standard_normal((dim,dim))+1j*rng.standard_normal((dim,dim)); Q,R=np.linalg.qr(A); return Q@np.diag(np.diag(R)/np.abs(np.diag(R)))
def embed_gate(Mcore, full_wires, nfull):
    kc=len(full_wires); N=2**nfull; M=np.zeros((N,N),dtype=complex)
    def core_idx(s):
        v=0
        for q in full_wires: v=(v<<1)|((s>>(nfull-1-q))&1)
        return v
    def set_bits(s,ci):
        for pos,q in enumerate(full_wires):
            bit=(ci>>(kc-1-pos))&1; s=(s & ~(1<<(nfull-1-q))) | (bit<<(nfull-1-q))
        return s
    for s in range(N):
        ci=core_idx(s)
        for co in range(2**kc):
            a=Mcore[co,ci]
            if a!=0: M[set_bits(s,co),s]+=a
    return M
def pkRec_mat(nw,w,T,pk): return embed_gate(pk,[0]+[w+j for j in range(1,T+1)],nw)
def pkCoh_mat(nw,w,T,k,pk): return embed_gate(pk,[1+k]+[w+j for j in range(1,T+1)],nw)
def ff_rec(nw,w,k):
    M=np.eye(2**nw,dtype=complex)
    for jc in range(k+1,w): M=cRz(nw,1+jc,0,angCanon(k,jc))@M
    return M
def ff_dist(nw,w,k):
    M=np.eye(2**nw,dtype=complex)
    for jc in range(k+1,w): M=cRz(nw,1+jc,1+k,angCanon(k,jc))@M
    return M
def meas_q(nw,q,rho): return pjk(nw,q,1)@rho@pjk(nw,q,1).conj().T + pjk(nw,q,0)@rho@pjk(nw,q,0).conj().T
def record(nw,k,rho):
    U=Xk(nw,0)@CNOT(nw,0,1+k)
    return U@(pjk(nw,0,1)@rho@pjk(nw,0,1).conj().T)@U.conj().T + pjk(nw,0,0)@rho@pjk(nw,0,0).conj().T

def rec_countdown(nw,w,T,pk_list,rho):        # recycled: stages w-1..0 ; stage k: H0;pkRec;ff_rec;H0;record
    for k in range(w-1,-1,-1):
        S=Hk(nw,0)@ff_rec(nw,w,k)@pkRec_mat(nw,w,T,pk_list[k])@Hk(nw,0)
        rho=record(nw,k,S@rho@S.conj().T)
    return rho
def dist_countdown(nw,w,T,pk_list,rho):       # distinct: stages w-1..0 ; stage k: H(1+k);pkCoh;ff_dist;H(1+k);measure(1+k)
    for k in range(w-1,-1,-1):
        S=Hk(nw,1+k)@ff_dist(nw,w,k)@pkCoh_mat(nw,w,T,k,pk_list[k])@Hk(nw,1+k)
        rho=meas_q(nw,1+k,S@rho@S.conj().T)
    return rho

def freshInput(nw,w,T,rho_work):
    rho=P0.copy()
    for _ in range(w): rho=np.kron(rho,P0)
    return np.kron(rho,rho_work)

print("=== STEP-5: recCountdownFaithful == distCountdownFaithful, GENERAL pkCore (per-stage distinct pk_k) ===")
worst=0.0
for (w,T) in [(2,1),(3,1),(2,2),(3,2)]:
    nw=1+w+T; wt=0.0
    for _ in range(4):
        pk_list=[rand_unitary(2**(1+T)) for _ in range(w)]   # a DISTINCT general (noncommuting) core per stage
        cw=rng.standard_normal(2**T)+1j*rng.standard_normal(2**T); cw/=np.linalg.norm(cw)
        rho0=freshInput(nw,w,T,np.outer(cw,cw.conj()))
        R=rec_countdown(nw,w,T,pk_list,rho0); D=dist_countdown(nw,w,T,pk_list,rho0)
        wt=max(wt,np.max(np.abs(np.diag(R)-np.diag(D))), np.max(np.abs(R-D)))  # diagonal AND full density
    print(f"  w={w} T={T}: worst |recCountdown - distCountdown| (diag & full) = {wt:.3e}")
    worst=max(worst,wt)
print(f"\nWORST: {worst:.3e}  => {'STEP-5 CONCLUSION HOLDS (full density, general per-stage pkCore)' if worst<1e-10 else 'FAILS'}")
