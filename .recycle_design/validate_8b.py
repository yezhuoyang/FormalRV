"""
STEP-8b STATEMENT LOCK.  Validate the single-register IQFT-bridge statement BEFORE Lean:

  For pure work state psi_w (rho_work = |psi_w><psi_w|), s < 2^w:
    sum_y  [ptraceFirst 1 (w+T) (recycled faithful countdown on freshInput)](pmi(s,y) diag)
      ==  sum_y | ( (IQFT_matrix(w) ⊗ I_T) · BR0 · psi_prep0 ) [s·2^T + y] |^2
  where
    psi_prep0 = PK_prep · H_prep · (|0..0>_records ⊗ psi_w)     on w+T wires (base-0 frame, wire-0 stripped),
    BR0       = bit-reversal permutation on the top w wires (identity on work)
                [ = the repo's bit_reversal_swaps w, mapped at base 0 ],
    IQFT_matrix(w)[y,x] = (1/sqrt(2^w)) exp(-2πi·x·y/2^w)       [repo IQFT_matrix, wire 0 = MSB indexing].

  This is the Lean 8b RHS shape:  prob_partial_meas (basis (2^w) s) (uc_eval(map (0+·)(IQFT w)) · (uc_eval(BR0) · psi_prep0))
  after the wire-0 spectator strip.  NON-VACUOUS: RHS uses the semantic DFT matrix, NOT the countdown circuit,
  so it independently checks  countdown-marginal == IQFT∘BR  (i.e. the uc_eval_map_qubits_IQFT_decomp direction
  and the BR·BR=1 insertion), plus every index convention (pmi = s·2^T+y, wire0=MSB, LSB-first record k=1+k).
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
def ladderAngle(base,k,jc): return -(math.pi/(2.0**(jc-(base+k))))
rng=np.random.default_rng(424242)

def pk_matrix(nw, ctrl, k, phi, Tbits):
    Nn=2**nw; M=np.eye(Nn,dtype=complex)
    for s in range(Nn):
        if ((s>>(nw-1-ctrl))&1)==1:
            m = s & ((1<<Tbits)-1)
            M[s,s]=np.exp(2j*np.pi*(2**k)*phi[m])
    return M

# ---------- recycled faithful countdown (EXACT mirror of recCountdownFaithful, as in validate_round3b) ----------
def recCohStageMatFaithful(nw, w, k, rec, pk_k):
    recCrz = np.eye(2**nw,dtype=complex)
    for jc in range(k+1, w):
        recCrz = cRz(nw, rec(jc), 0, ladderAngle(0,k,jc)) @ recCrz
    recCohStageMat = Hk(nw,0) @ recCrz
    return recCohStageMat @ pk_k @ Hk(nw,0)

def record_channel(nw, k, rec, rho):
    rk=rec(k); U=Xk(nw,0)@CNOT(nw,0,rk)
    return U@(projk(nw,0,1)@rho@projk(nw,0,1).conj().T)@U.conj().T + projk(nw,0,0)@rho@projk(nw,0,0).conj().T

def recycled_output(w, T, phi, rho_work):
    nw = 1+w+T
    rec = lambda jc: 1+jc
    rho = P0.copy()
    for _ in range(w): rho = np.kron(rho, P0)
    rho = np.kron(rho, rho_work)
    for k in range(w-1,-1,-1):
        pk_k = pk_matrix(nw, 0, k, phi, T)
        S = recCohStageMatFaithful(nw,w,k,rec,pk_k)
        rho = record_channel(nw,k,rec, S@rho@S.conj().T)
    return rho

def ptrace_first1(nw, rho):
    M=nw-1; out=np.zeros((2**M,2**M),dtype=complex)
    for a in range(2**M):
        for b in range(2**M):
            out[a,b]=rho[a,b]+rho[(1<<M)+a,(1<<M)+b]
    return out

# ---------- RHS: semantic IQFT_matrix ∘ BR on the phase-kicked prep (base-0, w+T wires) ----------
def IQFT_matrix(w):
    N=1<<w
    y,x=np.meshgrid(np.arange(N),np.arange(N),indexing='ij')
    return np.exp(-2j*np.pi*x*y/N)/np.sqrt(N)

def bit_reversal_perm(nw, w):
    """bit_reversal_swaps w on the TOP w wires (wires 0..w-1), identity on the rest.  Permutation matrix.
       Wire i <-> wire (w-1-i)."""
    Nn=1<<nw; M=np.zeros((Nn,Nn),dtype=complex)
    for s in range(Nn):
        d=s
        for i in range(w//2):
            j=w-1-i
            bi=(s>>(nw-1-i))&1; bj=(s>>(nw-1-j))&1
            if bi!=bj:
                d ^= (1<<(nw-1-i)) | (1<<(nw-1-j))
        M[d,s]=1
    return M

def psi_prep0(w, T, phi, psi_w):
    """base-0 frame (w+T wires): PKprep · Hprep · (|0..0>_records ⊗ psi_w).
       PKprep DESCENDING (pk(w-1) first ... pk(0) last) — matches Lean coherentPrepPk recursion."""
    nw=w+T
    psi=np.zeros(1<<nw,dtype=complex)
    psi[:1<<T]=psi_w                       # records (top w bits)=0, work = low T bits
    U=np.eye(1<<nw,dtype=complex)
    for k in range(w): U = Hk(nw,k)@U      # H on every record wire
    for k in range(w-1,-1,-1):             # DESCENDING: pk(w-1) applied first
        U = pk_matrix(nw, k, k, phi, T) @ U
    return U@psi

print("=== STEP-8b LOCK: recycled fibre-marginal  vs  |(IQFT_matrix ⊗ I_T)·BR0·psi_prep0|^2 ===")
worst=0.0
for (w,T) in [(1,1),(2,1),(3,1),(2,2),(3,2),(4,1)]:
    werr=0.0
    for trial in range(5):
        phi=rng.uniform(0,1,size=1<<T)
        cw=rng.standard_normal(1<<T)+1j*rng.standard_normal(1<<T); cw/=np.linalg.norm(cw)
        rho_work=np.outer(cw,cw.conj())
        # LHS: recycled marginal, fibre-summed at each record value s
        lhs_density = ptrace_first1(1+w+T, recycled_output(w,T,phi,rho_work))
        dL=np.real(np.diag(lhs_density))
        lhs=np.array([sum(dL[s*(1<<T)+y] for y in range(1<<T)) for s in range(1<<w)])
        # RHS: |(IQFT ⊗ I)·BR·psi_prep|^2 fibre-summed
        nw=w+T
        BR=bit_reversal_perm(nw,w)
        IQ=np.kron(IQFT_matrix(w), np.eye(1<<T))
        out=IQ@(BR@psi_prep0(w,T,phi,cw))
        pr=np.abs(out)**2
        rhs=np.array([sum(pr[s*(1<<T)+y] for y in range(1<<T)) for s in range(1<<w)])
        werr=max(werr,np.max(np.abs(lhs-rhs)))
    print(f"  w={w} T={T}: max|LHS-RHS| = {werr:.2e}")
    worst=max(worst,werr)
print(f"\nWORST: {worst:.3e}  =>  {'8b STATEMENT LOCKED' if worst<1e-9 else '8b statement WRONG — fix before Lean'}")
