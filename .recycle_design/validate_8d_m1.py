"""
8d-M1 STATEMENT LOCK.  The recycled-side EXPLICIT FORM of the pre-QFT vector, under abstract
controlled-step kick semantics, BEFORE Lean:

  Kicks: pkA_k, pkB_k on (1 control + t work) wires with
      pk_k |0>⊗φ      = |0>⊗φ                        (control-0 identity)
      pkA_k |1>⊗Φ(r)  = |1>⊗Φ(stepA_k(r))           (controlled step on a residue-indexed family Φ)
      pkB_k |1>⊗Φ(r)  = |1>⊗Φ(stepB_k(r))
  CLAIM:
      BR_A · BR_B · prepVec0Two(a,b,t,pkA,pkB,Φ(r0))
        = (1/sqrt(2^(a+b))) * sum_{eA<2^a, eB<2^b} |eA>_A ⊗ |eB>_B ⊗ Φ( applyA(eA, applyB(eB, r0)) )
  where applyB(eB, r) fires stepB_k for the SET BITS k of eB, and applyA likewise — with the ORDER
  induced by the descending folds (pk(w-1) hits the state FIRST): concretely we test the candidate
      applyX(e, r) = fold over k = w-1 down to 0? or 0 up to w-1?
  using NON-COMMUTING steps, so the order and any bit-reversal relabeling are pinned exactly.

  Model: Φ(r) = column r of a fixed Haar unitary W (an orthonormal family, so the controlled action
  is unitary on its span... to make pk_k a genuine unitary on the whole space we take stepX_k = a
  PERMUTATION of residues; non-commuting permutations pin the order).
"""
import numpy as np, math
rng=np.random.default_rng(20260720)

def kron_list(ops):
    r=np.array([[1]],dtype=complex)
    for o in ops: r=np.kron(r,o)
    return r
I2=np.eye(2,dtype=complex); H=np.array([[1,1],[1,-1]],dtype=complex)/np.sqrt(2)
def Hk(nw,k): return kron_list([I2]*k+[H]+[I2]*(nw-k-1))

def haar_unitary(n):
    z=(rng.standard_normal((n,n))+1j*rng.standard_normal((n,n)))/np.sqrt(2)
    q,r=np.linalg.qr(z); return q@np.diag(np.diag(r)/np.abs(np.diag(r)))

def controlled_perm_core(t, perm, W):
    """pk core on 1+t wires acting as a STEP ON THE FAMILY Φ(r)=W[:,r]:
       |0>⊗φ ↦ |0>⊗φ ; |1>⊗Φ(r) ↦ |1>⊗Φ(perm(r)).  Work block = W·P_perm·W†."""
    T=2**t
    P=np.zeros((T,T),dtype=complex)
    for m in range(T): P[perm[m],m]=1
    V=W@P@W.conj().T
    d=2**(1+t); M=np.zeros((d,d),dtype=complex)
    M[:T,:T]=np.eye(T)
    M[T:,T:]=V
    return M

def embed_core(nw, ctrl, work, U, t):
    Nn=2**nw; M=np.zeros((Nn,Nn),dtype=complex); d=2**(1+t)
    for s in range(Nn):
        c=(s>>(nw-1-ctrl))&1; w=0
        for i,q in enumerate(work): w=(w<<1)|((s>>(nw-1-q))&1)
        cin=(c<<t)|w
        for cout in range(d):
            amp=U[cout,cin]
            if amp==0: continue
            dd=s
            co=(cout>>t)&1
            dd=(dd & ~(1<<(nw-1-ctrl)))|(co<<(nw-1-ctrl))
            for i,q in enumerate(work):
                wb=(cout>>(t-1-i))&1
                dd=(dd & ~(1<<(nw-1-q)))|(wb<<(nw-1-q))
            M[dd,s]+=amp
    return M

def bit_reversal_block(nw, off, w):
    Nn=1<<nw; M=np.zeros((Nn,Nn),dtype=complex)
    for s in range(Nn):
        d=s
        for i in range(w//2):
            qi=off+i; qj=off+w-1-i
            bi=(s>>(nw-1-qi))&1; bj=(s>>(nw-1-qj))&1
            if bi!=bj: d ^= (1<<(nw-1-qi))|(1<<(nw-1-qj))
        M[d,s]=1
    return M

worst=0.0
for (a,b,t) in [(2,1,2),(2,2,2),(3,2,2)]:
    T=1<<t
    permsA=[rng.permutation(T) for _ in range(a)]
    permsB=[rng.permutation(T) for _ in range(b)]
    W=haar_unitary(T)          # Φ(r) := column r of W
    r0=int(rng.integers(T))
    nw=a+b+t; work=[a+b+i for i in range(t)]
    # prepVec0Two: H-all ; pkA-fold desc ; pkB-fold desc  on |0..0>⊗Φ(r0)
    psi=np.zeros(1<<nw,dtype=complex)
    psi[:T]=W[:,r0]
    U=np.eye(1<<nw,dtype=complex)
    for q in range(a+b): U=Hk(nw,q)@U
    for k in range(a-1,-1,-1):     # descending: pkA(a-1) FIRST
        U=embed_core(nw,k,work,controlled_perm_core(t,permsA[k],W),t)@U
    for k in range(b-1,-1,-1):
        U=embed_core(nw,a+k,work,controlled_perm_core(t,permsB[k],W),t)@U
    U=bit_reversal_block(nw,a,b)@U   # BR_B
    U=bit_reversal_block(nw,0,a)@U   # BR_A
    lhs=U@psi
    # candidate RHS: sum over (eA,eB), Φ(applyA(eA, applyB(eB, r0)))
    def apply_bits(perms, e, r, order):
        for k in order:
            if (e>>k)&1: r=int(perms[k][r])
        return r
    def rhs_vec(orderA, orderB, a_first):
        v=np.zeros(1<<nw,dtype=complex)
        for eA in range(1<<a):
            for eB in range(1<<b):
                if a_first:
                    r=apply_bits(permsA,eA,r0,orderA); r=apply_bits(permsB,eB,r,orderB)
                else:
                    r=apply_bits(permsB,eB,r0,orderB); r=apply_bits(permsA,eA,r,orderA)
                idx=(eA<<(b+t))|(eB<<t)
                v[idx:idx+T]+=W[:,r]
        return v/np.sqrt(1<<(a+b))
    cands={
        "Afirst A:asc B:asc":  rhs_vec(range(a), range(b), True),
        "Afirst A:desc B:desc":rhs_vec(range(a-1,-1,-1), range(b-1,-1,-1), True),
        "Bfirst A:asc B:asc":  rhs_vec(range(a), range(b), False),
        "Bfirst A:desc B:desc":rhs_vec(range(a-1,-1,-1), range(b-1,-1,-1), False),
    }
    print(f"a={a} b={b} t={t}:")
    best=None
    for name,v in cands.items():
        err=np.max(np.abs(lhs-v))
        print(f"   candidate applyBits order {name}: max err = {err:.2e}")
        if err<1e-9: best=name
    if best is None:
        print("   *** NO candidate matches — formula wrong, investigate ***")
        worst=1.0
print(f"\n=> {'M1 FORMULA LOCKED' if worst<1e-9 else 'M1 formula NOT locked'}")
