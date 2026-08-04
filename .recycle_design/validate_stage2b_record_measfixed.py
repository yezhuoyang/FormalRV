#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
STAGE-2b DECISIVE TEST — is the `hnew` obligation TRUE or FALSE, and does the perWindowBodyCoh
architecture telescope?

The INC-3 residual `hReadTail` in perWindowStage_deferral_and_diag_of_readDiag bundles:
  (hdiag) diag(perWindowBody j σ) = diag(perWindowBodyCoh j σ)                    [same input σ]
  (hnew)  ∀ i<wEmax, MeasFixed (recWireFF j i) (c_eval perWindowBodyCoh j σ)      [record fixed after COH body]

where
  perWindowBody   j = prep ; mulU j ; crossWindowFF   j ; scIQFTAt(MEASURES window) ; recyclePerBit(CNOT w→r; X w)
  perWindowBodyCoh j = prep ; mulU j ; crossWindowFFCoh j ; embedU(IQFT, NO measure) ; recyclePerBit(CNOT w→r; X w)

recordResetBody = CNOT(window_bit -> record) ; X(window_bit)   — a PURE UNITARY, no measurement.

CONCERN: in perWindowBodyCoh the coherent IQFT does NOT measure the window bits, so CNOT-copying a
still-coherent window bit onto the fresh record ENTANGLES it -> the record has cross-branch coherence
-> NOT MeasFixed.  If so, `hnew` is FALSE as stated and the architecture must change.

We settle this with an explicit density-matrix model (no shortcuts):
  (T2) MeasFixed(record) after the COHERENT body's recycle          — predict FALSE (entangled)
  (T3) MeasFixed(record) after the SEMICLASSICAL body's recycle     — predict TRUE  (measured)
  (T4) telescope: diag(BodyCoh_1 ∘ BodyCoh_0) == diag(Body_1 ∘ Body_0) on 2 windows — predict FALSE
       (coherent bodies are NOT diagonal-determined, so per-step diag-eq does not telescope)
  (T5) the ACTUAL target: diag(full semiclassical fold) == diag(fused)   — known TRUE (validate_recycling_deferred C)
  (FIX) MeasFixed(record) after a MEASURING-coherent body (IQFT ; MEASURE window ; recycle) — predict TRUE
        and telescope with the measuring-coherent body — predict TRUE.  This is the correct intermediate.
"""
import numpy as np, math
np.set_printoptions(precision=4, suppress=True, linewidth=160)

# ---- tiny gate helpers on an n-qubit statevector / density (qubit 0 = LSB) ----
def op_on(gate1, q, n):
    """embed a 1-qubit gate at wire q into n qubits (little-endian: wire q = bit q of the index)."""
    I = np.eye(2, dtype=complex)
    m = np.array([[1.0]], dtype=complex)
    for k in range(n):
        m = np.kron(gate1 if k == q else I, m)   # bit k occupies the k-th kron slot from the right
    return m

H = np.array([[1,1],[1,-1]], dtype=complex)/math.sqrt(2)
X = np.array([[0,1],[1,0]], dtype=complex)

def cnot(c, t, n):
    d = 1 << n
    M = np.zeros((d, d), dtype=complex)
    for v in range(d):
        w = v ^ ((1 << t) if (v >> c) & 1 else 0)
        M[w, v] = 1.0
    return M

def measure_channel_rho(rho, q, n):
    """measure wire q in Z: rho -> P0 rho P0 + P1 rho P1 (dephase wire q)."""
    d = 1 << n
    out = np.zeros_like(rho)
    for o in (0, 1):
        P = np.diag([1.0 if ((v >> q) & 1) == o else 0.0 for v in range(d)]).astype(complex)
        out += P @ rho @ P
    return out

def is_measfixed(rho, q, n, tol=1e-12):
    """MeasFixed q rho  <=>  rho == P0 rho P0 + P1 rho P1 (no coherence across wire-q branches)."""
    return float(np.max(np.abs(rho - measure_channel_rho(rho, q, n))))

# ==========================================================================================
# (T2)/(T3)/(FIX): the record-wire MeasFixed question, minimal 2-qubit model
#   wire 0 = window bit w (the reused wire), wire 1 = record r (fresh |0>)
#   The window bit, after the read, is in a SUPERPOSITION alpha|0> + beta|1> (coherent read output).
#   recyclePerBit = CNOT(w->r) ; X(w).
# ==========================================================================================
print("="*100); print("STAGE-2b: is the RECORD MeasFixed after each body's recycle?  (wire0=window w, wire1=record r)"); print("="*100)
n = 2
# window bit in a generic superposition (this is what the coherent IQFT leaves before recycle)
alpha, beta = math.cos(0.7), math.sin(0.7)*np.exp(1j*0.9)
psi_w = np.array([alpha, beta], dtype=complex)
psi = np.kron(np.array([1,0],dtype=complex), psi_w)   # r=|0>, w=superposition  (little-endian: w=bit0)
rho0 = np.outer(psi, psi.conj())

recycle = op_on(X,0,n) @ cnot(0,1,n)   # CNOT(w=0 -> r=1) then X(w=0)

# COHERENT body tail: window still coherent, then recycle
rho_coh = recycle @ rho0 @ recycle.conj().T
t2 = is_measfixed(rho_coh, 1, n)   # record = wire 1

# SEMICLASSICAL body tail: MEASURE window first, then recycle
rho_meas = measure_channel_rho(rho0, 0, n)
rho_sc = recycle @ rho_meas @ recycle.conj().T
t3 = is_measfixed(rho_sc, 1, n)

# FIX: MEASURING-coherent tail: coherent read output, MEASURE window, then recycle (== semiclassical tail here)
rho_fix = recycle @ measure_channel_rho(rho0, 0, n) @ recycle.conj().T
tfix = is_measfixed(rho_fix, 1, n)

print(f"  (T2)  MeasFixed(record) after COHERENT recycle  (no measure) : deviation {t2:.2e}  -> {'FIXED' if t2<1e-9 else 'NOT FIXED (entangled) -> hnew FALSE'}")
print(f"  (T3)  MeasFixed(record) after SEMICLASSICAL recycle (measure): deviation {t3:.2e}  -> {'FIXED (ok)' if t3<1e-9 else 'NOT FIXED'}")
print(f"  (FIX) MeasFixed(record) after MEASURING-coherent recycle     : deviation {tfix:.2e}  -> {'FIXED (ok)' if tfix<1e-9 else 'NOT FIXED'}")

# ==========================================================================================
# (T4)/(T5): does the per-step diagonal equality TELESCOPE through coherent bodies?
#   Minimal 2-window abstract model: 2 window wires w0,w1 (coherent), read = H then (measure or not).
#   We compare the FULL 2-window fold diagonals of the semiclassical vs coherent bodies.
#   Body_j on wire wj: H(wj) ; [read: measure wj | coherent: nothing] ; CNOT(wj->rj) ; X(wj).
#   (This isolates the telescoping question; the multiply/coset content is diagonal-irrelevant here.)
# ==========================================================================================
print("\n"+"="*100); print("STAGE-2b TELESCOPE: diag(coherent fold) vs diag(semiclassical fold), 2 windows"); print("="*100)
# wires: w0=0, w1=1, r0=2, r1=3  (n=4). Start |0000>.
N4 = 4
def body(rho, wj, rj, measuring):
    rho = op_on(H, wj, N4) @ rho @ op_on(H, wj, N4).conj().T   # H prep on window wire
    if measuring:
        rho = measure_channel_rho(rho, wj, N4)                  # the READ measures wj
    rho = cnot(wj, rj, N4) @ rho @ cnot(wj, rj, N4).conj().T    # CNOT window->record
    rho = op_on(X, wj, N4) @ rho @ op_on(X, wj, N4).conj().T    # X reset window
    return rho

start = np.zeros((1<<N4,1<<N4),dtype=complex); start[0,0]=1.0
sc  = body(body(start, 0, 2, True ), 1, 3, True )   # semiclassical fold (measuring reads)
coh = body(body(start, 0, 2, False), 1, 3, False)   # coherent fold (no measure)
diag_sc  = np.real(np.diag(sc))
diag_coh = np.real(np.diag(coh))
t4 = float(np.max(np.abs(diag_sc - diag_coh)))
# and per-step, same input, single body diag-eq (the thing that IS provable):
one_sc  = body(start, 0, 2, True )
one_coh = body(start, 0, 2, False)
t_step = float(np.max(np.abs(np.real(np.diag(one_sc)) - np.real(np.diag(one_coh)))))
print(f"  per-step (same input) diag(Body_0) == diag(BodyCoh_0)      : {t_step:.2e}  -> {'EQUAL (hdiag ok)' if t_step<1e-9 else 'DIFFER'}")
print(f"  (T4) telescoped diag(BodyCoh_1∘BodyCoh_0) == diag(Body_1∘Body_0): {t4:.2e}  -> {'telescopes' if t4<1e-9 else 'DOES NOT telescope (coherent fold diag != semiclassical fold diag)'}")

print("\n"+"="*100)
print("VERDICT")
print("="*100)
hnew_false = t2 > 1e-9
telescope_broken = t4 > 1e-9
print(f"  hnew (record MeasFixed after COHERENT body): {'FALSE — architecture must change' if hnew_false else 'true'}")
print(f"  perWindowBodyCoh telescoping: {'BROKEN — coherent bodies are not diagonal-determined' if telescope_broken else 'ok'}")
print(f"  FIX (measuring-coherent read leaves record MeasFixed): {'YES' if tfix<1e-9 else 'no'}")
if hnew_false or telescope_broken:
    print("\n  ==> The coherent (no-measure) read is the wrong intermediate.  The read must KEEP the window\n"
          "      measurement (deferred, not deleted): perWindowBodyCoh's read := coherent IQFT ; MEASURE window.\n"
          "      Then (a) records genuinely become MeasFixed (hnew TRUE), and (b) the measuring bodies telescope.")
