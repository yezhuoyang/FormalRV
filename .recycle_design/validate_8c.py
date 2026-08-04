"""
STEP-8c STATEMENT LOCK.  Validate the TWO-REGISTER recycled wiring BEFORE Lean:

  Recycled two-register object on dim = 1 + ((a+b) + t):
    wire 0 = ONE shared reused wire; [1,1+a) = A-records; [1+a,1+a+b) = B-records; [1+a+b, .) = work.
    Run register A's faithful recycled countdown FIRST (stages k=a-1..0, ladder within A-records only,
    pk = A-kick_k on wire0+work), THEN register B's (stages k=b-1..0, records at OFFSET a, ladder within
    B-records only, pk = B-kick_k).

  CLAIM (the Lean 8c target):  for pure work psi_w, s < 2^(a+b):
    sum_y [ptraceFirst 1 ((a+b)+t) rho_out](s*2^t+y diag)
      ==  sum_y | ( (IQFT_matrix(a) ⊗ IQFT_matrix(b) ⊗ I_t) · BR_A · BR_B · psi_prep ) [s*2^t+y] |^2
  where
    psi_prep = PKB_desc · PKA_desc · H^{⊗(a+b)} · (|0..0>_{a+b} ⊗ psi_w)      (ALL A-kicks BEFORE all B-kicks;
               within each register DESCENDING k=w-1 first),
    BR_A = bit-reversal on wires [0,a); BR_B = bit-reversal on wires [a,a+b)   (the liftedTwoRegQFT layout:
               A-records = top a bits of s, B-records = next b bits).

  pk cores: run BOTH (i) GENERAL NON-COMMUTING unitaries on (control ⊗ work) for A and B — locks every order
  convention — and (ii) the physical ENTANGLED controlled-U (modmult-style commuting) case.
"""
import numpy as np, math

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
def cRz(nw,c,t,theta):
    Nn=2**nw; M=np.eye(Nn,dtype=complex)
    for s in range(Nn):
        if ((s>>(nw-1-c))&1)==1 and ((s>>(nw-1-t))&1)==1: M[s,s]=np.exp(1j*theta)
    return M
def ladderAngle(k,jc): return -(math.pi/(2.0**(jc-k)))   # stage-index based (angCanon: depends on jc-k only)
rng=np.random.default_rng(777)

def haar_unitary(n):
    z=(rng.standard_normal((n,n))+1j*rng.standard_normal((n,n)))/np.sqrt(2)
    q,r=np.linalg.qr(z); q=q@np.diag(np.diag(r)/np.abs(np.diag(r)))
    return q

def embed_core(nw, ctrl_wire, work_wires, U_core, t):
    """Embed a (1+t)-qubit core unitary U_core (qubit 0 = control, qubits 1..t = work) onto
       wires (ctrl_wire, work_wires[0..t-1]) of the nw-wire frame."""
    Nn=2**nw; M=np.zeros((Nn,Nn),dtype=complex)
    others=[q for q in range(nw) if q!=ctrl_wire and q not in work_wires]
    core_dim=2**(1+t)
    for s in range(Nn):
        cbit=(s>>(nw-1-ctrl_wire))&1
        wval=0
        for i,wq in enumerate(work_wires):
            wval=(wval<<1)|((s>>(nw-1-wq))&1)
        cin=(cbit<<t)|wval
        for cout in range(core_dim):
            amp=U_core[cout,cin]
            if amp==0: continue
            d=s
            cb_o=(cout>>t)&1
            d=(d & ~(1<<(nw-1-ctrl_wire))) | (cb_o<<(nw-1-ctrl_wire))
            for i,wq in enumerate(work_wires):
                wb=(cout>>(t-1-i))&1
                d=(d & ~(1<<(nw-1-wq))) | (wb<<(nw-1-wq))
            M[d,s]+=amp   # accumulate: fine since (s -> column) injective per s
    # NOTE: columns built independently; M is the embedded unitary
    return M

def record_channel(nw, rec_wire, rho):
    U=Xk(nw,0)@CNOT(nw,0,rec_wire)
    return U@(projk(nw,0,1)@rho@projk(nw,0,1).conj().T)@U.conj().T + projk(nw,0,0)@rho@projk(nw,0,0).conj().T

def recycled_two_reg(a,b,t,pkA_cores,pkB_cores,rho_work):
    """A-records [1,1+a), B-records [1+a,1+a+b), work [1+a+b, .).  A first, then B."""
    nw=1+a+b+t
    work=[1+a+b+i for i in range(t)]
    rho=P0.copy()
    for _ in range(a+b): rho=np.kron(rho,P0)
    rho=np.kron(rho,rho_work)
    # register A: stages k=a-1..0, records rec_A(k)=1+k, ladder over A-records (k,a)
    for k in range(a-1,-1,-1):
        crz=np.eye(2**nw,dtype=complex)
        for jc in range(k+1,a):
            crz = cRz(nw,1+jc,0,ladderAngle(k,jc)) @ crz
        S = Hk(nw,0) @ crz @ embed_core(nw,0,work,pkA_cores[k],t) @ Hk(nw,0)
        rho = record_channel(nw,1+k, S@rho@S.conj().T)
    # register B: stages k=b-1..0, records rec_B(k)=1+a+k, ladder over B-records
    for k in range(b-1,-1,-1):
        crz=np.eye(2**nw,dtype=complex)
        for jc in range(k+1,b):
            crz = cRz(nw,1+a+jc,0,ladderAngle(k,jc)) @ crz
        S = Hk(nw,0) @ crz @ embed_core(nw,0,work,pkB_cores[k],t) @ Hk(nw,0)
        rho = record_channel(nw,1+a+k, S@rho@S.conj().T)
    return rho

def ptrace_first1(nw, rho):
    M=nw-1; out=np.zeros((2**M,2**M),dtype=complex)
    for i in range(2**M):
        for j in range(2**M):
            out[i,j]=rho[i,j]+rho[(1<<M)+i,(1<<M)+j]
    return out

def IQFT_matrix(w):
    N=1<<w
    y,x=np.meshgrid(np.arange(N),np.arange(N),indexing='ij')
    return np.exp(-2j*np.pi*x*y/N)/np.sqrt(N)

def bit_reversal_block(nw, off, w):
    """bit reversal on wires [off, off+w) of an nw-wire frame."""
    Nn=1<<nw; M=np.zeros((Nn,Nn),dtype=complex)
    for s in range(Nn):
        d=s
        for i in range(w//2):
            qi=off+i; qj=off+w-1-i
            bi=(s>>(nw-1-qi))&1; bj=(s>>(nw-1-qj))&1
            if bi!=bj: d ^= (1<<(nw-1-qi)) | (1<<(nw-1-qj))
        M[d,s]=1
    return M

def coherent_side(a,b,t,pkA_cores,pkB_cores,psi_w):
    """(IQFT_a ⊗ IQFT_b ⊗ I) · BR_A · BR_B · psi_prep ;  psi_prep = PKB_desc·PKA_desc·H_all·(|0>⊗psi_w).
       Frame: [0,a)=A-controls, [a,a+b)=B-controls, [a+b,.)=work."""
    nw=a+b+t
    work=[a+b+i for i in range(t)]
    psi=np.zeros(1<<nw,dtype=complex); psi[:1<<t]=psi_w
    U=np.eye(1<<nw,dtype=complex)
    for q in range(a+b): U=Hk(nw,q)@U
    for k in range(a-1,-1,-1):   # A DESCENDING first
        U=embed_core(nw,k,work,pkA_cores[k],t)@U
    for k in range(b-1,-1,-1):   # then B DESCENDING
        U=embed_core(nw,a+k,work,pkB_cores[k],t)@U
    U = bit_reversal_block(nw,a,b) @ U     # BR_B
    U = bit_reversal_block(nw,0,a) @ U     # BR_A  (disjoint blocks, order irrelevant)
    IQ = np.kron(np.kron(IQFT_matrix(a),IQFT_matrix(b)),np.eye(1<<t))
    return IQ@(U@psi)

def controlled_phase_core(t,phi,p):
    """physical kick: controlled-U^{2^p}, U diagonal with phases phi (modmult-style, entangling)."""
    d=2**(1+t); M=np.eye(d,dtype=complex)
    for m in range(2**t):
        M[(1<<t)|m,(1<<t)|m]=np.exp(2j*np.pi*(2**p)*phi[m])
    return M

def general_core(t):
    """controlled-GENERAL-unitary: block-diag(I, V) with V Haar on work — still 'controlled' but V's
       for different k NON-COMMUTING."""
    d=2**(1+t); M=np.eye(d,dtype=complex)
    V=haar_unitary(2**t)
    M[(1<<t):,(1<<t):]=V
    return M

def freeform_core(t):
    """FULLY GENERAL Haar unitary on (control ⊗ work) — NOT controlled.  The Lean theorem quantifies
       over arbitrary WellTyped pkCore, so this case must hold too."""
    return haar_unitary(2**(1+t))

print("=== STEP-8c LOCK: recycled two-register (shared wire, A then B) vs liftedTwoRegQFT-shape coherent ===")
worst=0.0
for (a,b,t) in [(1,1,1),(2,1,1),(1,2,1),(2,2,1),(2,2,2),(3,2,1)]:
    for kind in ("physical","general","freeform"):
        werr=0.0
        for trial in range(3):
            cw=rng.standard_normal(1<<t)+1j*rng.standard_normal(1<<t); cw/=np.linalg.norm(cw)
            if kind=="physical":
                phiA=rng.uniform(0,1,size=1<<t); phiB=rng.uniform(0,1,size=1<<t)
                pkA=[controlled_phase_core(t,phiA,k) for k in range(a)]
                pkB=[controlled_phase_core(t,phiB,k) for k in range(b)]
            elif kind=="general":
                pkA=[general_core(t) for _ in range(a)]
                pkB=[general_core(t) for _ in range(b)]
            else:
                pkA=[freeform_core(t) for _ in range(a)]
                pkB=[freeform_core(t) for _ in range(b)]
            rho_out=recycled_two_reg(a,b,t,pkA,pkB,np.outer(cw,cw.conj()))
            marg=ptrace_first1(1+a+b+t,rho_out)
            dL=np.real(np.diag(marg))
            lhs=np.array([sum(dL[s*(1<<t)+y] for y in range(1<<t)) for s in range(1<<(a+b))])
            out=coherent_side(a,b,t,pkA,pkB,cw)
            pr=np.abs(out)**2
            rhs=np.array([sum(pr[s*(1<<t)+y] for y in range(1<<t)) for s in range(1<<(a+b))])
            werr=max(werr,np.max(np.abs(lhs-rhs)))
        print(f"  a={a} b={b} t={t} [{kind:8s}]: max|LHS-RHS| = {werr:.2e}")
        worst=max(worst,werr)
print(f"\nWORST: {worst:.3e}  =>  {'8c STATEMENT LOCKED' if worst<1e-9 else '8c statement WRONG — fix before Lean'}")
