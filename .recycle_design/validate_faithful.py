"""
Numeric validation of a FAITHFUL qubit-recycled semiclassical IQFT object,
BEFORE writing any Lean (per validate-core-objects-before-building).

Contrast with the FALSE repo object (recCohStageMat, .autoresearch/full_bridge_check.py):
  FALSE: feed-forward crz TARGETS the reset |0> reused wire 0  -> phases vanish -> angle-independent.
  FAITHFUL (here): at each stage k the reused wire is LOADED with input-k (phase-carrying),
                   THEN feed-forward classical phases from recorded bits, THEN H, THEN measure/record/reset.
                   i.e. it reproduces the CLOSED semiClassicalCountdownAt per-stage action
                   (scCPhase jc (base+k): phase on the LIVE processed wire base+k) on a reused-in-time wire.

Convention matches the repo / full_bridge_check.py:
  wire i = i-th kron factor, wire 0 = MSB (outermost).  cphase fires iff BOTH control&target = 1.
  ladderAngleAt(base,k,jc) = -pi / 2^(jc-(base+k))   (INVERSE QFT, negative angle).

We compare the recycled RECORD distribution to the COHERENT inverse-QFT (coherentCountdown_U) Born
distribution, with the SAME input, at the REAL ladder angles.  Target: max discrepancy ~ 1e-15.
"""
import numpy as np
import math
from collections import defaultdict

# ---------- coherent (distinct-wire) reference: matches full_bridge_check.coherentCountdown_U ----------
H1 = np.array([[1,1],[1,-1]], dtype=complex)/np.sqrt(2)

def apply_H(psi, j, n):
    psi = psi.reshape([2]*n); ax = j          # wire j = axis j (wire 0 outermost = axis 0)
    psi = np.moveaxis(np.tensordot(H1, psi, axes=([1],[ax])), 0, ax)
    return psi.reshape(-1)

def ladderAngle(base, k, jc):
    return -(math.pi / (2.0**(jc-(base+k))))

def coherent_iqft_dist(w, psi, ang):
    """coherentCountdown_U on w wires: for k=w-1..0, apply crz-fold (controls jc in (k,w), target k), then H(k).
       ang[k][jc] is the phase. Then Born-measure all w wires.  psi: length-2^w input state."""
    s = psi.astype(complex).copy()
    for k in range(w-1, -1, -1):
        # crz fold: for jc in (k, w): phase ang[k][jc] on states with bit k = 1 AND bit jc = 1
        for jc in range(k+1, w):
            for idx in range(1<<w):
                bk = (idx >> (w-1-k)) & 1
                bj = (idx >> (w-1-jc)) & 1
                if bk == 1 and bj == 1:
                    s[idx] *= np.exp(1j*ang[k][jc])
        s = apply_H(s, k, w)
    return np.abs(s)**2

# ---------- FAITHFUL recycled object (one reused wire + classical records + feed-forward) ----------
def recycled_record_dist(w, load_qubit, ang):
    """One reused wire, w classical record slots.  Process stage k = w-1 .. 0:
         (1) LOAD input-k onto the reused wire: single-qubit state load_qubit(k)  (a length-2 complex vec).
         (2) FEED-FORWARD: for jc in (k, w) with recorded bit==1, apply phase ang[k][jc] on the |1> branch.
         (3) H on the reused wire.
         (4) MEASURE the reused wire -> record bit k ; reset.
       Returns distribution over the w-bit record string (record k -> bit position, see alignment below).
       For a PRODUCT input the reused wire disentangles after each reset, so each stage is a single qubit
       given the classical records -> exact branch enumeration over the reused wire alone."""
    dist = defaultdict(float)
    def rec(k, bits, prob):
        if k < 0:
            dist[frozenset_to_key(bits, w)] += prob
            return
        q = load_qubit(k).astype(complex).copy()          # (1) load input-k  [q0, q1]
        for jc in range(k+1, w):                            # (2) feed-forward from recorded higher bits
            if bits.get(jc, 0) == 1:
                q[1] *= np.exp(1j*ang[k][jc])
        q = H1 @ q                                          # (3) H
        for o in (0,1):                                     # (4) measure/record/reset
            p = abs(q[o])**2
            if p > 1e-15:
                nb = dict(bits); nb[k] = o
                rec(k-1, nb, prob*p)
    rec(w-1, {}, 1.0)
    return dist

def frozenset_to_key(bits, w):
    # record k -> its measured outcome; assemble an integer with record-k at bit position k
    return sum(bits[k] << k for k in range(w))

# ---------- experiment: PRODUCT phase-kick input (the physically-recycled case) ----------
rng = np.random.default_rng(7)

def product_input_state(w, phis):
    """coherent input = tensor over wires k of (|0> + e^{i phi_k}|1>)/sqrt2, wire 0 outermost."""
    s = np.array([1.0], dtype=complex)
    for k in range(w):
        qk = np.array([1.0, np.exp(1j*phis[k])], dtype=complex)/np.sqrt(2)
        s = np.kron(s, qk)
    return s

print("=== FAITHFUL recycled vs coherent IQFT, PRODUCT phase-kick input, REAL ladder angles ===")
worst_overall = 0.0
for w in (2,3,4,5):
    ang = {k:{jc: ladderAngle(0,k,jc) for jc in range(k+1,w)} for k in range(w)}
    worst_direct = 0.0; worst_rev = 0.0
    for trial in range(8):
        phis = rng.uniform(0, 2*np.pi, size=w)
        psi = product_input_state(w, phis)
        dc = coherent_iqft_dist(w, psi, ang)                       # coherent Born over w bits (bit i at 2^(w-1-i))
        # recycled: load_qubit(k) = (|0>+e^{i phi_k}|1>)/sqrt2  (the same phase-kick)
        loadq = lambda k: np.array([1.0, np.exp(1j*phis[k])], dtype=complex)/np.sqrt(2)
        drd = recycled_record_dist(w, loadq, ang)                  # record-k at bit position k
        # coherent index: bit for wire i sits at 2^(w-1-i)  (wire 0 outermost = MSB)
        # recycled key: record k sits at 2^k. Try direct (record k <-> wire k) and reversed (record k <-> wire w-1-k).
        dcv_wirek_at_pos_k = np.zeros(1<<w)   # remap coherent so wire k's bit -> position k (LSB-first records)
        dcv_wirek_at_pos_wk = np.zeros(1<<w)  # wire k's bit -> position w-1-k
        for idx in range(1<<w):
            bits_wire = [(idx >> (w-1-i)) & 1 for i in range(w)]   # bits_wire[i] = wire i's bit
            key_direct = sum(bits_wire[k] << k for k in range(w))
            key_rev    = sum(bits_wire[k] << (w-1-k) for k in range(w))
            dcv_wirek_at_pos_k[key_direct] += dc[idx]
            dcv_wirek_at_pos_wk[key_rev]   += dc[idx]
        drv = np.array([drd.get(y,0.0) for y in range(1<<w)])
        worst_direct = max(worst_direct, np.max(np.abs(dcv_wirek_at_pos_k - drv)))
        worst_rev    = max(worst_rev,    np.max(np.abs(dcv_wirek_at_pos_wk - drv)))
    print(f"  w={w}: worst|recycled - coherent| direct={worst_direct:.2e}  reversed={worst_rev:.2e}  "
          f"(min={min(worst_direct,worst_rev):.2e})")
    worst_overall = max(worst_overall, min(worst_direct, worst_rev))
print(f"\nWORST over all w (best alignment): {worst_overall:.3e}  => {'FAITHFUL (matches)' if worst_overall<1e-9 else 'MISMATCH'}")
