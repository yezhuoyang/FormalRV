"""
ROUND-3b STATEMENT LOCK.  Mirror the Lean objects EXACTLY and confirm the cross-dim record-marginal identity
with the precise index shape RecMarginalIdentitySingle uses, BEFORE writing Lean (per user: numeric-test tedious
parametric wiring first).

Lean objects mirrored:
  recCohStageMat w k ang rec        = uc_eval(H 0) * recCrzFold(rec,0,ang k,[k+1,w))         [degenerate core]
  recCohStageMatFaithful w k ang rec pk = recCohStageMat * uc_eval(pk k) * uc_eval(H 0)       [faithful core]
  recCrzFold(rec,0,ang k,list)      = fold controlled_Rz(rec jc, 0, ang k jc)
  recCohCountdownFaithful w ang rec pk : k=w-1..0, conj by recCohStageMatFaithful then record_channel_k
  record_channel_k                  = measure wire 0 ; CNOT 0->rec k ; reset wire 0
  LHS marginal                      = ptraceFirst 1 (w+T) (output)   [trace reused wire 0, keep (records++work) block]

Frame: n = 1 + w + T wires (wire 0 outermost/MSB = reused control; wires 1..w = records rec k = 1+k;
       wires 1+w..1+w+T-1 = work).  pk k = controlled-U^{2^k} from work onto reused wire 0 (the modmult phase-kick).

Coherent RHS target = embedU(coherentCountdownAt (w+T) 0 w) on sigma, where
       sigma = (prod_k controlled-U^{2^k} on control k)(H^{⊗w} on controls[0,w))(|0>_controls (x) rho_work)   [the "pk relocated wire0->wire k"].
       coherentCountdownAt (w+T) 0 w = compose_{k=w-1..0} [ H_k · crzFoldMat(controls [k+1,w), target k) ]     [uc_eval, coherentLadderAt].

We check the PER-(control=o, work=y) DIAGONAL slice:  is recycled ptrace-marginal[idx] == coherent[idx]  for
EVERY idx = combine(control=o over block-wires [0,w), work=y over [w,w+T)) ?   (stronger than work-traced marginal).
Also report the work-TRACED marginal error for contrast.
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
def cRz(nw,c,t,theta):   # controlled_Rz: phase e^{i theta} iff wire c=1 AND wire t=1  (QFT controlled-phase)
    Nn=2**nw; M=np.eye(Nn,dtype=complex)
    for s in range(Nn):
        if ((s>>(nw-1-c))&1)==1 and ((s>>(nw-1-t))&1)==1: M[s,s]=np.exp(1j*theta)
    return M
def ladderAngle(base,k,jc): return -(math.pi/(2.0**(jc-(base+k))))
rng=np.random.default_rng(31337)

def pk_matrix(nw, ctrl, k, phi, Tbits):
    """controlled-U^{2^k} from work onto wire `ctrl`: phase exp(2 pi i 2^k phi_m) when ctrl=1 and work=m.
       Work = the low Tbits wires."""
    Nn=2**nw; M=np.eye(Nn,dtype=complex)
    for s in range(Nn):
        if ((s>>(nw-1-ctrl))&1)==1:
            m = s & ((1<<Tbits)-1)
            M[s,s]=np.exp(2j*np.pi*(2**k)*phi[m])
    return M

# ---------- recycled faithful coherent-core countdown (mirrors recCohCountdownFaithful) ----------
def recCohStageMatFaithful(nw, w, k, rec, pk_k):
    # recCohStageMat = H0 * recCrzFold(rec,0,ang k,[k+1,w))  ; faithful = recCohStageMat * pk_k * H0
    recCrz = np.eye(2**nw,dtype=complex)
    for jc in range(k+1, w):
        recCrz = cRz(nw, rec(jc), 0, ladderAngle(0,k,jc)) @ recCrz     # controls rec jc, target wire 0
    recCohStageMat = Hk(nw,0) @ recCrz
    return recCohStageMat @ pk_k @ Hk(nw,0)

def record_channel(nw, k, rec, rho):
    rk=rec(k); U=Xk(nw,0)@CNOT(nw,0,rk)
    return U@(projk(nw,0,1)@rho@projk(nw,0,1).conj().T)@U.conj().T + projk(nw,0,0)@rho@projk(nw,0,0).conj().T

def recycled_output(w, T, phi, rho_work):
    nw = 1+w+T
    rec = lambda jc: 1+jc                         # record wire for stage jc = 1+jc
    # pk k = controlled-U^{2^k} from work (low T bits) onto reused wire 0
    # input: |0><0|_0 (x) |0..0>_records (x) rho_work
    rho = P0.copy()
    for _ in range(w): rho = np.kron(rho, P0)
    rho = np.kron(rho, rho_work)
    for k in range(w-1,-1,-1):
        pk_k = pk_matrix(nw, 0, k, phi, T)
        S = recCohStageMatFaithful(nw,w,k,rec,pk_k)
        rho = record_channel(nw,k,rec, S@rho@S.conj().T)
    return rho    # DensityMat on nw = 1+w+T

def ptrace_first1(nw, rho):
    """ptraceFirst 1 (nw-1): trace the FIRST (outermost/MSB) wire -> density on (nw-1) wires."""
    M=nw-1; out=np.zeros((2**M,2**M),dtype=complex)
    for a in range(2**M):
        for b in range(2**M):
            out[a,b]=rho[0*(2**M)+a,0*(2**M)+b]+rho[1*(2**M)+a,1*(2**M)+b]
    return out

# ---------- coherent target: embedU(coherentCountdownAt (w+T) 0 w) on sigma ----------
def coherent_countdown_U(nw, w):
    U=np.eye(2**nw,dtype=complex)
    for k in range(w-1,-1,-1):
        crz=np.eye(2**nw,dtype=complex)
        for jc in range(k+1,w):
            crz = cRz(nw, jc, k, ladderAngle(0,k,jc)) @ crz    # controls jc, target k
        U = (Hk(nw,k) @ crz) @ U
    return U

def coherent_output(w, T, phi, rho_work):
    nw=w+T                                        # controls [0,w), work [w,w+T)
    # sigma = (prod_k controlled-U^{2^k} on control k)(H^{⊗w})(|0>_controls (x) rho_work)
    psi0 = np.zeros((2**nw,2**nw),dtype=complex)
    # build density: |0>_controls (x) rho_work
    base = np.zeros((2**nw,2**nw),dtype=complex)
    for a in range(2**T):
        for b in range(2**T):
            base[a, b]=rho_work[a,b]              # controls=0 (top w bits 0), work = low T bits
    Hw=np.eye(2**nw,dtype=complex)
    for k in range(w): Hw = Hk(nw,k)@Hw
    PKw=np.eye(2**nw,dtype=complex)
    for k in range(w): PKw = pk_matrix(nw,k,k,phi,T)@PKw       # controlled-U^{2^k} on control wire k
    Pre = PKw @ Hw
    sigma = Pre @ base @ Pre.conj().T
    U = coherent_countdown_U(nw,w)
    return U @ sigma @ U.conj().T                 # DensityMat on w+T

print("=== ROUND-3b LOCK: recycled ptrace-marginal vs coherentCountdownAt, per-(control,work) slice ===")
worst_slice=0.0; worst_traced=0.0
for (w,T) in [(2,1),(3,1),(2,2),(3,2),(4,1)]:
    ws=0.0; wt=0.0
    for trial in range(5):
        phi=rng.uniform(0,1,size=1<<T)
        cw=rng.standard_normal(1<<T)+1j*rng.standard_normal(1<<T); cw/=np.linalg.norm(cw)
        rho_work=np.outer(cw,cw.conj())
        rec_out = recycled_output(w,T,phi,rho_work)
        lhs = ptrace_first1(1+w+T, rec_out)       # density on (w+T): block-wires [0,w)=records, [w,w+T)=work
        rhs = coherent_output(w,T,phi,rho_work)   # density on (w+T): [0,w)=controls, [w,w+T)=work
        dL=np.real(np.diag(lhs)); dR=np.real(np.diag(rhs))
        ws=max(ws, np.max(np.abs(dL-dR)))         # PER-(o,y) diagonal slice
        # work-traced marginal (sum over work y): control distribution over 2^w
        def trace_work(diag):
            out=np.zeros(1<<w)
            for idx in range(1<<(w+T)):
                o = idx >> T                       # top w bits = control
                out[o]+=diag[idx]
            return out
        wt=max(wt, np.max(np.abs(trace_work(dL)-trace_work(dR))))
    print(f"  w={w} T={T}: per-slice max|LHS-RHS| = {ws:.2e} ; work-traced marginal err = {wt:.2e}")
    worst_slice=max(worst_slice,ws); worst_traced=max(worst_traced,wt)
print(f"\nWORST per-slice: {worst_slice:.3e}  =>  {'PER-SLICE HOLDS (use partial_meas_index diagonal shape)' if worst_slice<1e-9 else 'per-slice FAILS; only work-traced holds'}")
print(f"WORST work-traced: {worst_traced:.3e}")
