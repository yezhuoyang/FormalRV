"""
Numerical confidence for the F1 gadget + per-stage lemma + PAPER FAITHFULNESS, mirroring the EXACT Lean objects
(embRec/embCoh embeddings, canonical angles, my stage order) BEFORE formalizing. Per user: validate wiring +
be absolutely paper-faithful.

Frame n = 1 + w + T (wire 0 outermost/MSB): wire 0 = reused control; records = wires [1,1+w) (rec k = 1+k);
work = wires [1+w, 1+w+T).  Core (for pkCore): wire 0 = control, wires 1..T = work.
embRec: core j -> full (j=0 -> 0 ; j>=1 -> w+j).   embCoh k: core j -> full (j=0 -> 1+k ; j>=1 -> w+j).
angCanon k j = ladderAngle(1,k,1+j) = -pi/2^(j-k)  (matches scStageAt base 1 after the swap).

TESTS:
 (A) F1: record_channel_k(rho) == SWAP(0,1+k) . measure_0(rho) . SWAP(0,1+k)   [rec k must be |0>]
 (B) per-stage: recStageFaithful_k(rho) == distStageFaithful_k(rho)  on fresh rho (wire0,rec k = |0>), general pkCore
 (C) PAPER FAITHFULNESS/order: my-order stage (H;pk;ff;H) vs paper-order stage (H;ff;pk;H),
     for CONTROLLED pkCore (block-diag on control = the physical modmult) vs GENERAL pkCore.
"""
import numpy as np, math
np.set_printoptions(linewidth=200)
rng = np.random.default_rng(20260720)
I2=np.eye(2,dtype=complex); H1=np.array([[1,1],[1,-1]],dtype=complex)/np.sqrt(2)
X=np.array([[0,1],[1,0]],dtype=complex); P0=np.array([[1,0],[0,0]],dtype=complex); P1=np.array([[0,0],[0,1]],dtype=complex)
def kron_list(ops):
    r=np.array([[1]],dtype=complex)
    for o in ops: r=np.kron(r,o)
    return r
def op1(nw,w,g):
    o=[I2]*nw; o[w]=g; return kron_list(o)
def Hk(nw,k): return op1(nw,k,H1)
def Xk(nw,k): return op1(nw,k,X)
def projk(nw,k,b): return op1(nw,k,P0 if b==0 else P1)
def CNOT(nw,c,t):
    N=2**nw; M=np.zeros((N,N),dtype=complex)
    for s in range(N):
        bc=(s>>(nw-1-c))&1; M[s^((bc)<<(nw-1-t)),s]=1
    return M
def SWAP(nw,a,bq):
    N=2**nw; M=np.zeros((N,N),dtype=complex)
    for s in range(N):
        ba=(s>>(nw-1-a))&1; bb=(s>>(nw-1-bq))&1
        d=s
        d=(d & ~(1<<(nw-1-a))) | (bb<<(nw-1-a))
        d=(d & ~(1<<(nw-1-bq))) | (ba<<(nw-1-bq))
        M[d,s]=1
    return M
def cRz(nw,c,t,th):
    N=2**nw; M=np.eye(N,dtype=complex)
    for s in range(N):
        if ((s>>(nw-1-c))&1)==1 and ((s>>(nw-1-t))&1)==1: M[s,s]=np.exp(1j*th)
    return M
def ladderAngle(base,k,jc): return -(math.pi/(2.0**(jc-(base+k))))
def angCanon(k,j): return ladderAngle(1,k,1+j)

def rand_unitary(dim):
    A=rng.standard_normal((dim,dim))+1j*rng.standard_normal((dim,dim))
    Q,R=np.linalg.qr(A); return Q@np.diag(np.diag(R)/np.abs(np.diag(R)))
def rand_density(m):
    N=2**m; A=rng.standard_normal((N,N))+1j*rng.standard_normal((N,N)); r=A@A.conj().T; return r/np.trace(r)

def embed_gate(Mcore, full_wires, nfull):
    """Place core unitary Mcore (2^len(full_wires) dim, core-wire order = full_wires order) onto `full_wires` of nfull, id elsewhere."""
    kc=len(full_wires); N=2**nfull; M=np.zeros((N,N),dtype=complex)
    other=[q for q in range(nfull) if q not in full_wires]
    def core_idx(s):
        v=0
        for q in full_wires: v=(v<<1)|((s>>(nfull-1-q))&1)
        return v
    def set_bits(s, ci):
        # write core bits ci onto full_wires of s
        for pos,q in enumerate(full_wires):
            bit=(ci>>(kc-1-pos))&1
            s=(s & ~(1<<(nfull-1-q))) | (bit<<(nfull-1-q))
        return s
    for s in range(N):
        ci=core_idx(s)
        for co in range(2**kc):
            amp=Mcore[co,ci]
            if amp!=0:
                d=set_bits(s,co); M[d,s]+=amp
    return M

def pkRec_mat(nw,w,T,pkCore):
    wires=[0]+[w+j for j in range(1,T+1)]   # embRec: 0, w+1..w+T
    return embed_gate(pkCore, wires, nw)
def pkCoh_mat(nw,w,T,k,pkCore):
    wires=[1+k]+[w+j for j in range(1,T+1)] # embCoh k: 1+k, w+1..w+T
    return embed_gate(pkCore, wires, nw)

def feedforward_rec(nw,w,k):   # recycledLadderFold coherent core: ctrl rec jc=1+jc, target 0
    M=np.eye(2**nw,dtype=complex)
    for jc in range(k+1,w): M=cRz(nw,1+jc,0,angCanon(k,jc))@M
    return M
def feedforward_dist(nw,w,k):  # scLadderAt base1: ctrl 1+jc, target 1+k
    M=np.eye(2**nw,dtype=complex)
    for jc in range(k+1,w): M=cRz(nw,1+jc,1+k,angCanon(k,jc))@M
    return M

def measure0(nw,rho): return projk(nw,0,1)@rho@projk(nw,0,1).conj().T + projk(nw,0,0)@rho@projk(nw,0,0).conj().T
def measure_q(nw,q,rho): return projk(nw,q,1)@rho@projk(nw,q,1).conj().T + projk(nw,q,0)@rho@projk(nw,q,0).conj().T
def record_channel(nw,k,rho):   # measure 0 ; CNOT 0->(1+k) ; X 0   (on |1> branch)
    U=Xk(nw,0)@CNOT(nw,0,1+k)
    return U@(projk(nw,0,1)@rho@projk(nw,0,1).conj().T)@U.conj().T + projk(nw,0,0)@rho@projk(nw,0,0).conj().T

def recStage_myorder(nw,w,T,k,pkCore,rho):   # H0; pkRec; ff_rec; H0 ; record
    S=Hk(nw,0)@feedforward_rec(nw,w,k)@pkRec_mat(nw,w,T,pkCore)@Hk(nw,0)
    return record_channel(nw,k,S@rho@S.conj().T)
def recStage_paperorder(nw,w,T,k,pkCore,rho): # H0; ff_rec; pkRec; H0 ; record   (paper: feedforward BEFORE modmult)
    S=Hk(nw,0)@pkRec_mat(nw,w,T,pkCore)@feedforward_rec(nw,w,k)@Hk(nw,0)
    return record_channel(nw,k,S@rho@S.conj().T)
def distStage_myorder(nw,w,T,k,pkCore,rho):   # H(1+k); pkCoh; ff_dist; H(1+k); measure(1+k)
    S=Hk(nw,1+k)@feedforward_dist(nw,w,k)@pkCoh_mat(nw,w,T,k,pkCore)@Hk(nw,1+k)
    return measure_q(nw,1+k,S@rho@S.conj().T)

def force_zero(nw,q,rho): return projk(nw,q,0)@rho@projk(nw,q,0).conj().T / np.trace(projk(nw,q,0)@rho@projk(nw,q,0).conj().T).real

def controlled_pkCore(T):   # |0><0|(x)I + |1><1|(x)U  = the physical controlled-modmult (control = core wire 0)
    U=rand_unitary(2**T); N=2**(1+T); M=np.zeros((N,N),dtype=complex)
    M[:2**T,:2**T]=np.eye(2**T); M[2**T:,2**T:]=U; return M

print("=== (A) F1: record_channel_k == SWAP(0,1+k) . measure_0 . SWAP(0,1+k)  (rec k = |0>) ===")
wA=0.0
for (w,T) in [(2,1),(3,1),(3,2)]:
    for k in range(w):
        nw=1+w+T
        for _ in range(3):
            rho=rand_density(nw); rho=force_zero(nw,1+k,rho)   # rec k = |0>
            lhs=record_channel(nw,k,rho)
            rhs=SWAP(nw,0,1+k)@measure0(nw,rho)@SWAP(nw,0,1+k).conj().T
            wA=max(wA,np.max(np.abs(lhs-rhs)))
print(f"  worst |record_channel - swap.measure| = {wA:.3e}  => {'F1 EXACT' if wA<1e-12 else 'F1 FAILS'}")

print("\n=== (B) per-stage: recStage_myorder == distStage_myorder  (fresh wire0,rec k=|0>), GENERAL pkCore ===")
wB=0.0
for (w,T) in [(2,1),(3,1),(2,2),(3,2)]:
    for k in range(w):
        nw=1+w+T
        for _ in range(3):
            pkCore=rand_unitary(2**(1+T))            # GENERAL (not controlled)
            rho=rand_density(nw); rho=force_zero(nw,0,rho); rho=force_zero(nw,1+k,rho)  # wire0 & rec k |0>
            wB=max(wB,np.max(np.abs(recStage_myorder(nw,w,T,k,pkCore,rho)-distStage_myorder(nw,w,T,k,pkCore,rho))))
print(f"  worst |recStage - distStage| (general pkCore) = {wB:.3e}  => {'PER-STAGE EXACT' if wB<1e-12 else 'FAILS'}")

print("\n=== (C) PAPER FAITHFULNESS: my-order vs paper-order stage (feedforward<->modmult swap) ===")
for label,mk in [("CONTROLLED pkCore (physical modmult)", controlled_pkCore), ("GENERAL pkCore", lambda T: rand_unitary(2**(1+T)))]:
    wC=0.0
    for (w,T) in [(2,1),(3,1),(3,2)]:
        for k in range(w):
            nw=1+w+T
            for _ in range(3):
                pkCore=mk(T)
                rho=rand_density(nw); rho=force_zero(nw,0,rho); rho=force_zero(nw,1+k,rho)
                wC=max(wC,np.max(np.abs(recStage_myorder(nw,w,T,k,pkCore,rho)-recStage_paperorder(nw,w,T,k,pkCore,rho))))
    print(f"  {label:38s}: worst |my-order - paper-order| = {wC:.3e}  => {'ORDERS AGREE (faithful)' if wC<1e-12 else 'ORDERS DIFFER'}")
