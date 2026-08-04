"""
STEP 6-7 numerical confidence (exact Lean-object mirror, GENERAL per-stage pkCore):
 (1) PREFIX EXTRACTION (step 6): c_eval(distCountdownFaithful)(freshInput)
        == c_eval(bareCountdown)(coherentPrepInput),
     where bareCountdown = per stage [ crzFold(ctrl 1+jc>k, tgt 1+k) ; H(1+k) ; measure(1+k) ]  (= semiClassicalCountdownAt 1 w w, coherent core),
     coherentPrepInput = (all H(1+k)) then (all pkCoh_k) applied to freshInput  (the H;pk prefixes gathered to the front).
 (2) CONCLUSION (step 6 + h2foldAt): c_eval(distCountdownFaithful)(freshInput) DIAG
        == c_eval(coherentCountdownAt unitary)(coherentPrepInput) DIAG.
 (h2foldAt [bareCountdown diag == coherentCountdownAt diag] is a CLOSED Lean lemma; included here only as an end-to-end check.)
distCountdownFaithful stage = H(1+k) ; pkCoh_k ; scStageAt(1,w,k); scStageAt = scLadderAt ; measure(1+k);
scLadderAt = crzFold(ctrl 1+jc, tgt 1+k) ; H(1+k)  (coherent core = scStageAt under MeasFixed-on-records; records are measured by higher stages first).
"""
import numpy as np, math
rng=np.random.default_rng(90210)
I2=np.eye(2,dtype=complex); H1=np.array([[1,1],[1,-1]],dtype=complex)/np.sqrt(2)
P0=np.array([[1,0],[0,0]],dtype=complex); P1=np.array([[0,0],[0,1]],dtype=complex)
def kl(ops):
    r=np.array([[1]],dtype=complex)
    for o in ops: r=np.kron(r,o)
    return r
def op1(nw,w,g):
    o=[I2]*nw; o[w]=g; return kl(o)
def Hk(nw,k): return op1(nw,k,H1)
def pjk(nw,k,b): return op1(nw,k,P0 if b==0 else P1)
def cRz(nw,c,t,th):
    N=2**nw; M=np.eye(N,dtype=complex)
    for s in range(N):
        if ((s>>(nw-1-c))&1)==1 and ((s>>(nw-1-t))&1)==1: M[s,s]=np.exp(1j*th)
    return M
def ladderAngle(base,k,jc): return -(math.pi/(2.0**(jc-(base+k))))
def angCanon(k,j): return ladderAngle(1,k,1+j)
def rand_unitary(dim):
    A=rng.standard_normal((dim,dim))+1j*rng.standard_normal((dim,dim)); Q,R=np.linalg.qr(A); return Q@np.diag(np.diag(R)/np.abs(np.diag(R)))
def embed_gate(Mcore, wires, nfull):
    kc=len(wires); N=2**nfull; M=np.zeros((N,N),dtype=complex)
    def ci(s):
        v=0
        for q in wires: v=(v<<1)|((s>>(nfull-1-q))&1)
        return v
    def setb(s,c):
        for pos,q in enumerate(wires):
            b=(c>>(kc-1-pos))&1; s=(s&~(1<<(nfull-1-q)))|(b<<(nfull-1-q))
        return s
    for s in range(N):
        c=ci(s)
        for co in range(2**kc):
            a=Mcore[co,c]
            if a!=0: M[setb(s,co),s]+=a
    return M
def pkCoh_mat(nw,w,T,k,pk): return embed_gate(pk,[1+k]+[w+j for j in range(1,T+1)],nw)
def ff(nw,w,k):
    M=np.eye(2**nw,dtype=complex)
    for jc in range(k+1,w): M=cRz(nw,1+jc,1+k,angCanon(k,jc))@M
    return M
def meas(nw,q,rho): return pjk(nw,q,1)@rho@pjk(nw,q,1).conj().T + pjk(nw,q,0)@rho@pjk(nw,q,0).conj().T
def freshInput(nw,w,T,rw):
    rho=P0.copy()
    for _ in range(w): rho=np.kron(rho,P0)
    return np.kron(rho,rw)

def distCountdown(nw,w,T,pk_list,rho):        # H(1+k);pkCoh;ff;H(1+k);measure(1+k), stages w-1..0
    for k in range(w-1,-1,-1):
        S=Hk(nw,1+k)@ff(nw,w,k)@pkCoh_mat(nw,w,T,k,pk_list[k])@Hk(nw,1+k)
        rho=meas(nw,1+k,S@rho@S.conj().T)
    return rho
def bareCountdown(nw,w,T,rho):                # ff;H(1+k);measure(1+k), stages w-1..0  (NO prefix) = semiClassicalCountdownAt 1 w w
    for k in range(w-1,-1,-1):
        S=Hk(nw,1+k)@ff(nw,w,k)
        rho=meas(nw,1+k,S@rho@S.conj().T)
    return rho
def coherentPrepInput(nw,w,T,pk_list,rho):    # coherentPrepInput def: (all H(1+k)) then (all pkCoh_k) applied to freshInput
    for k in range(w):  rho = Hk(nw,1+k)@rho@Hk(nw,1+k).conj().T           # coherentPrepH fold (all H first)
    for k in range(w):
        U=pkCoh_mat(nw,w,T,k,pk_list[k]); rho=U@rho@U.conj().T             # coherentPrepPk fold (then all pk)
    return rho
def coherentCountdown_U(nw,w):                # coherentCountdownAt 1 w w (unitary): stages w-1..0, coherentLadderAt=H(1+k).crzFold
    U=np.eye(2**nw,dtype=complex)
    for k in range(w-1,-1,-1): U=(Hk(nw,1+k)@ff(nw,w,k))@U
    return U

print("=== (1) PREFIX EXTRACTION: distCountdownFaithful(freshInput) == bareCountdown(coherentPrepInput)  [full density, general pk] ===")
w1=0.0
for (w,T) in [(2,1),(3,1),(2,2),(3,2)]:
    nw=1+w+T; wt=0.0
    for _ in range(4):
        pk=[rand_unitary(2**(1+T)) for _ in range(w)]
        cw=rng.standard_normal(2**T)+1j*rng.standard_normal(2**T); cw/=np.linalg.norm(cw)
        f=freshInput(nw,w,T,np.outer(cw,cw.conj()))
        lhs=distCountdown(nw,w,T,pk,f); rhs=bareCountdown(nw,w,T,coherentPrepInput(nw,w,T,pk,f))
        wt=max(wt,np.max(np.abs(lhs-rhs)))
    print(f"  w={w} T={T}: worst |dist - bare(prep)| (full density) = {wt:.3e}")
    w1=max(w1,wt)
print(f"  => {'PREFIX EXTRACTION HOLDS' if w1<1e-10 else 'FAILS'}  (worst {w1:.3e})")

print("\n=== (2) CONCLUSION: distCountdownFaithful(freshInput) DIAG == coherentCountdownAt(coherentPrepInput) DIAG  [general pk] ===")
w2=0.0
for (w,T) in [(2,1),(3,1),(2,2),(3,2)]:
    nw=1+w+T; wt=0.0
    for _ in range(4):
        pk=[rand_unitary(2**(1+T)) for _ in range(w)]
        cw=rng.standard_normal(2**T)+1j*rng.standard_normal(2**T); cw/=np.linalg.norm(cw)
        f=freshInput(nw,w,T,np.outer(cw,cw.conj()))
        dl=np.real(np.diag(distCountdown(nw,w,T,pk,f)))
        U=coherentCountdown_U(nw,w); cp=coherentPrepInput(nw,w,T,pk,f); dr=np.real(np.diag(U@cp@U.conj().T))
        wt=max(wt,np.max(np.abs(dl-dr)))
    print(f"  w={w} T={T}: worst |distDiag - coherentDiag| = {wt:.3e}")
    w2=max(w2,wt)
print(f"  => {'STEP 6-7 CONCLUSION HOLDS' if w2<1e-10 else 'FAILS'}  (worst {w2:.3e})")
