"""
Version B: FAITHFUL recycled semiclassical IQFT with a GENUINELY ENTANGLED work register
(the physically-recycled phase-estimation case, and the case the EH weld actually produces:
 the QFT control is entangled with the oracle/accumulator output).

Setup (standard iterative phase estimation with recycling):
  - Work register: T qubits, input state |work> = sum_m c_m |m>  (arbitrary superposition).
  - Diagonal unitary U = diag(e^{2 pi i phi_m}) on the work register (work basis states are eigenstates).
  - ONE reused control wire.  Stage k (k = w-1 .. 0):
        prep reused wire |+>;  controlled-U^{2^k} phase-kick (phase e^{2 pi i 2^k phi_m} on reused=1 (x) |m>);
        feed-forward Rz from recorded higher bits;  H;  measure reused wire -> record bit k; reset.
    The work register stays ENTANGLED with the record across stages (superposition of eigenphases).
  - COHERENT counterpart: w control wires each |+>, controlled-U^{2^k} on control wire k, coherent IQFT
    on the w control wires, Born-measure the w control wires (work register traced out).

Claim to validate: recycled RECORD distribution == coherent CONTROL-WIRE measurement distribution,
at the REAL ladder angles, to ~1e-15.  This is the deferred-measurement principle with entanglement.
"""
import numpy as np, math
from collections import defaultdict

H1 = np.array([[1,1],[1,-1]], dtype=complex)/np.sqrt(2)
def ladderAngle(base,k,jc): return -(math.pi/(2.0**(jc-(base+k))))
rng = np.random.default_rng(2024)

def coherent_pe_dist(w, T, phi, cwork):
    """w control wires (wire 0..w-1) then T work wires (wire w..w+T-1).
       control wire j controls U^{2^j} (LSB j=0 gets U^1).  Then coherent IQFT on control wires. Born-measure controls."""
    n = w + T
    # build state: (H|0>)^w (x) |work>
    s = np.zeros(1<<n, dtype=complex)
    for m in range(1<<T):
        s[m] += cwork[m]                     # controls all |0>, work=|m>  -> amplitude at index m
    # apply H to each control wire (wire j, j in [0,w))
    s = s.reshape([2]*n)
    for j in range(w):
        s = np.moveaxis(np.tensordot(H1, s, axes=([1],[j])), 0, j)
    s = s.reshape(-1)
    # controlled-U^{2^j}: phase exp(2 pi i 2^j phi_m) when control wire j =1 and work=m
    for idx in range(1<<n):
        for j in range(w):
            if (idx >> (n-1-j)) & 1:
                m = idx & ((1<<T)-1)                        # work = low T bits
                s[idx] *= np.exp(2j*np.pi * (2**j) * phi[m])
    # coherent IQFT on control wires: for k=w-1..0: crz fold (controls jc in (k,w) target k), then H(k)
    ang = {k:{jc:ladderAngle(0,k,jc) for jc in range(k+1,w)} for k in range(w)}
    s = s.reshape([2]*n)
    for k in range(w-1,-1,-1):
        s = s.reshape(-1)
        for jc in range(k+1,w):
            for idx in range(1<<n):
                if ((idx>>(n-1-k))&1)==1 and ((idx>>(n-1-jc))&1)==1:
                    s[idx]*=np.exp(1j*ang[k][jc])
        s = s.reshape([2]*n)
        s = np.moveaxis(np.tensordot(H1, s, axes=([1],[k])), 0, k)
    s = s.reshape(-1)
    # Born-measure the w control wires, trace work
    dist = np.zeros(1<<w)
    for idx in range(1<<n):
        cbits = [ (idx>>(n-1-j))&1 for j in range(w) ]      # control wire j bit
        key = sum(cbits[j] << j for j in range(w))          # wire j -> position j
        dist[key] += abs(s[idx])**2
    return dist

def recycled_pe_dist(w, T, phi, cwork):
    """ONE reused control wire + T-qubit work register (state carried, entangled).  Temporal stages k=w-1..0.
       Wire 0 = reused control, wires 1..T = work.  Branch-enumerate the reused-wire measurement; carry work amplitudes."""
    ang = {k:{jc:ladderAngle(0,k,jc) for jc in range(k+1,w)} for k in range(w)}
    dist = defaultdict(float)
    # joint state of (reused wire, work): store as vector over 2^(1+T); reused wire is MSB
    # start: work = cwork, reused wire will be freshly prepped each stage.
    def rec(k, work_vec, bits, prob):
        if k < 0:
            dist[sum(bits[j]<<j for j in range(w))] += prob; return
        # prep reused wire |0>, load work_vec  -> joint |0>|work>
        # H on reused -> (|0>+|1>)/sqrt2 (x) work
        # controlled-U^{2^k}: phase exp(2 pi i 2^k phi_m) on reused=1 (x) |m>
        # feed-forward: for jc in (k,w) recorded 1 -> phase ang[k][jc] on reused=1
        # H on reused ; measure reused -> outcome o; collapsed work carried.
        T2 = 1<<T
        joint = np.zeros(2*T2, dtype=complex)               # index = reused_bit*T2 + m
        for m in range(T2):
            joint[0*T2+m] = work_vec[m]                     # |0>|work>
        # H on reused wire (MSB): mix bit-0 blocks
        newj = np.zeros_like(joint)
        for m in range(T2):
            a0 = joint[0*T2+m]; a1 = joint[1*T2+m]
            newj[0*T2+m] = (a0+a1)/np.sqrt(2); newj[1*T2+m] = (a0-a1)/np.sqrt(2)
        joint = newj
        # controlled-U^{2^k} phase-kick on reused=1
        for m in range(T2):
            joint[1*T2+m] *= np.exp(2j*np.pi*(2**k)*phi[m])
        # feed-forward classical phases on reused=1
        for jc in range(k+1,w):
            if bits.get(jc,0)==1:
                for m in range(T2):
                    joint[1*T2+m] *= np.exp(1j*ang[k][jc])
        # H on reused
        newj = np.zeros_like(joint)
        for m in range(T2):
            a0 = joint[0*T2+m]; a1 = joint[1*T2+m]
            newj[0*T2+m] = (a0+a1)/np.sqrt(2); newj[1*T2+m] = (a0-a1)/np.sqrt(2)
        joint = newj
        # measure reused wire, carry collapsed work (reset reused for next stage)
        for o in (0,1):
            branch = joint[o*T2:(o+1)*T2].copy()
            p = float(np.vdot(branch, branch).real)
            if p > 1e-15:
                nb = dict(bits); nb[k]=o
                rec(k-1, branch/np.sqrt(p), nb, prob*p)
    rec(w-1, cwork.astype(complex).copy(), {}, 1.0)
    return np.array([dist.get(y,0.0) for y in range(1<<w)])

print("=== FAITHFUL recycled (entangled work register, controlled-U^{2^k} phase-kick) vs coherent PE ===")
worst=0.0
for (w,T) in [(2,1),(3,1),(2,2),(3,2),(4,2)]:
    wtrial=0.0
    for trial in range(6):
        phi = rng.uniform(0,1,size=1<<T)                    # eigenphases in [0,1)
        cw  = rng.standard_normal(1<<T)+1j*rng.standard_normal(1<<T); cw/=np.linalg.norm(cw)
        dc = coherent_pe_dist(w,T,phi,cw)
        dr = recycled_pe_dist(w,T,phi,cw)
        wtrial = max(wtrial, np.max(np.abs(dc-dr)))
    print(f"  w={w} T={T}: worst|recycled_record - coherent_control| over 6 trials = {wtrial:.3e}"
          f"  (sums {dc.sum():.4f}/{dr.sum():.4f})")
    worst=max(worst,wtrial)
print(f"\nWORST over all (w,T): {worst:.3e}  => {'FAITHFUL (entangled case matches)' if worst<1e-9 else 'MISMATCH'}")
