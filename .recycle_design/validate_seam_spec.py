#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
validate_seam_spec.py  --  NUMERICAL VALIDATION of the GE2021 ideal-QFT seam obligation
======================================================================================

`CircProgramSeam.ProgramSeam.realizes` is called "the entire remaining gap" repo-wide:

    realizes : progOutcomeDist prog env aenv dim kctrl rho = Pref

Before proving it, MEASURE it.  Six checks, each with an attributable negative control.

Conventions matched to the repo exactly:
  * qubit 0 is the MOST significant bit  (`pad_u dim n M = I_{2^n} (x) M (x) I_{2^(dim-n-1)}`,
    Core/UnitarySem/GateMatricesAndPadding.lean:253)
  * `partialMeasDensity (2^k) x rho` sums rho[x*2^(dim-k)+y, x*2^(dim-k)+y] over y
    (Shor/MeasuredQPE.lean:74-78)  ==>  it reads the TOP k wires, i.e. band [0, k).

Run:  python .recycle_design/validate_seam_spec.py
"""

import numpy as np

np.random.seed(20260803)
FAIL = []


def check(name, cond, detail=""):
    tag = "PASS" if cond else "**FAIL**"
    if not cond:
        FAIL.append(name)
    print(f"  [{tag}] {name}" + (f"   {detail}" if detail else ""))


def tvd(p, q):
    return 0.5 * float(np.sum(np.abs(np.asarray(p) - np.asarray(q))))


# ----------------------------------------------------------------------------------
# register model
# ----------------------------------------------------------------------------------
def band_marginal(rho, dim, lo, w):
    """Diagonal Born marginal of the wire band [lo, lo+w), qubit 0 = MSB.

    lo = 0 reproduces `partialMeasDensity (2^w) x rho` exactly."""
    diag = np.real(np.diag(rho))
    out = np.zeros(1 << w)
    shift = dim - lo - w
    for idx in range(1 << dim):
        out[(idx >> shift) & ((1 << w) - 1)] += diag[idx]
    return out


def qft_matrix(n):
    d = 1 << n
    w = np.exp(2j * np.pi / d)
    return np.array([[w ** (j * k) for k in range(d)] for j in range(d)]) / np.sqrt(d)


def kron_all(mats):
    out = np.array([[1.0 + 0j]])
    for m in mats:
        out = np.kron(out, m)
    return out


# ==================================================================================
print(__doc__.split("Run:")[0])
print("=" * 86)
print("C1.  THE BAND DEFECT -- `progOutcomeDist` reads wires [0,kctrl), the shipped env")
print("     puts the PRODUCT register there (pBase=0) and the exponent record at 500.")
print("=" * 86)

# Ekera-Hastad two-register shape, faithful to `twoRegOracleState` / `liftedTwoRegQFT`:
#   |e1>_A |e2>_B |g^e1 * x^e2 mod N>_T
N, g, dlog = 15, 7, 3           # ord_15(7) = 4
x = pow(g, dlog, N)             # the discrete-log target
a, b, t = 2, 2, 4               # A, B control registers; T target (4 bits holds 15)
dim = a + b + t

# --- layout 1: CONTROL ON TOP  (what the two-register QFT model assumes) -----------
psi_ctrl_top = np.zeros(1 << dim, dtype=complex)
for e1 in range(1 << a):
    for e2 in range(1 << b):
        val = (pow(g, e1, N) * pow(x, e2, N)) % N
        idx = (e1 << (b + t)) | (e2 << t) | val
        psi_ctrl_top[idx] += 1.0
psi_ctrl_top /= np.linalg.norm(psi_ctrl_top)

U_read = kron_all([qft_matrix(a), qft_matrix(b), np.eye(1 << t)])
rho_after = U_read @ np.outer(psi_ctrl_top, psi_ctrl_top.conj()) @ U_read.conj().T

P_exponent = band_marginal(rho_after, dim, 0, a + b)      # the read we WANT

# --- layout 2: TARGET/PRODUCT ON TOP  (the shipped layout: pBase = 0) --------------
# same physical state, registers permuted so the product register occupies wires [0,t)
perm = np.zeros(1 << dim, dtype=int)
for e1 in range(1 << a):
    for e2 in range(1 << b):
        for v in range(1 << t):
            src = (e1 << (b + t)) | (e2 << t) | v
            dst = (v << (a + b)) | (e1 << b) | e2
            perm[dst] = src
rho_shipped = rho_after[np.ix_(perm, perm)]

# `progOutcomeDist ... kctrl = a+b` on the SHIPPED layout reads wires [0, a+b) = the
# TOP (a+b) bits of the PRODUCT register.
P_seam_band = band_marginal(rho_shipped, dim, 0, a + b)
# what it SHOULD read: the exponent band, which now sits at offset t
P_record_band = band_marginal(rho_shipped, dim, t, a + b)

print(f"  exponent read  P_exponent   = {np.round(P_exponent, 4)}")
print(f"  seam band  [0,{a+b})        = {np.round(P_seam_band, 4)}")
print(f"  record band[{t},{t+a+b})       = {np.round(P_record_band, 4)}")
print(f"  TVD(seam band, exponent read) = {tvd(P_seam_band, P_exponent):.6f}")
print(f"  TVD(record band, exponent read) = {tvd(P_record_band, P_exponent):.3e}")

check("C1a the record band reproduces the exponent read exactly",
      tvd(P_record_band, P_exponent) < 1e-12,
      f"TVD = {tvd(P_record_band, P_exponent):.2e}")
check("C1b the SEAM's band [0,kctrl) does NOT -- it reads the product register",
      tvd(P_seam_band, P_exponent) > 0.2,
      f"TVD = {tvd(P_seam_band, P_exponent):.4f}")
# C1c -- the sharp test.  Vary the SECRET (the discrete log) and ask which band moves.
# The product register's value set is the cyclic subgroup <g>, hit with equal multiplicity
# for every d, so its marginal is d-INDEPENDENT.  The exponent read's peaks are not.
def read_bands(d_secret):
    xs = pow(g, d_secret, N)
    v = np.zeros(1 << dim, dtype=complex)
    for e1 in range(1 << a):
        for e2 in range(1 << b):
            val = (pow(g, e1, N) * pow(xs, e2, N)) % N
            v[(e1 << (b + t)) | (e2 << t) | val] += 1.0
    v /= np.linalg.norm(v)
    r = U_read @ np.outer(v, v.conj()) @ U_read.conj().T
    rs = r[np.ix_(perm, perm)]
    return band_marginal(rs, dim, 0, a + b), band_marginal(rs, dim, t, a + b)

seam_by_d, rec_by_d = {}, {}
for d_ in (1, 2, 3):
    seam_by_d[d_], rec_by_d[d_] = read_bands(d_)
seam_spread = max(tvd(seam_by_d[i], seam_by_d[j]) for i in (1, 2, 3) for j in (1, 2, 3))
rec_spread = max(tvd(rec_by_d[i], rec_by_d[j]) for i in (1, 2, 3) for j in (1, 2, 3))
print(f"  varying the SECRET d in {{1,2,3}}:")
print(f"    max TVD across d, SEAM band [0,kctrl) = {seam_spread:.3e}")
print(f"    max TVD across d, RECORD band         = {rec_spread:.4f}")
check("C1c the SEAM band is BLIND to the secret -- identical for every discrete log",
      seam_spread < 1e-12, f"max TVD across d = {seam_spread:.2e}")
check("C1d ...while the RECORD band moves with it, so only that band carries the answer",
      rec_spread > 0.1, f"max TVD across d = {rec_spread:.4f}")

# ==================================================================================
print()
print("=" * 86)
print("C2.  `Pref` IS A FREE PARAMETER -- the existential seam cannot separate a correct")
print("     program from a broken one, because each supplies its own reference.")
print("=" * 86)

rho_no_qft = np.outer(psi_ctrl_top, psi_ctrl_top.conj())        # 'program' that skips the QFT
P_correct = band_marginal(rho_after, dim, 0, a + b)
P_broken = band_marginal(rho_no_qft, dim, 0, a + b)

print(f"  correct read  = {np.round(P_correct, 4)}")
print(f"  no-QFT read   = {np.round(P_broken, 4)}")
print(f"  TVD(correct, broken) = {tvd(P_correct, P_broken):.4f}")
check("C2a the two programs are genuinely different",
      tvd(P_correct, P_broken) > 0.1, f"TVD = {tvd(P_correct, P_broken):.4f}")
check("C2b yet EACH satisfies `exists Pref, realizes` at Pref := its own distribution",
      tvd(P_correct, P_correct) == 0.0 and tvd(P_broken, P_broken) == 0.0,
      "so the existential form is satisfied by both -- it separates nothing")

# ==================================================================================
print()
print("=" * 86)
print("C3.  `rho` IS FREE TOO -- DensityMat carries no positivity / trace condition, so")
print("     rho = 0 is a legal input and every program realises the zero distribution.")
print("=" * 86)

rho_zero = np.zeros((1 << dim, 1 << dim), dtype=complex)
P_zero_correct = band_marginal(rho_zero, dim, 0, a + b)
P_zero_broken = band_marginal(rho_zero, dim, 0, a + b)
check("C3a at rho = 0 the correct program's distribution is identically 0",
      np.allclose(P_zero_correct, 0.0))
check("C3b ...and so is the broken one's -- the obligation holds for BOTH",
      np.allclose(P_zero_broken, 0.0) and tvd(P_zero_correct, P_zero_broken) == 0.0,
      "a spec satisfied by every program at a legal input is not a spec")

# ==================================================================================
print()
print("=" * 86)
print("C4.  `dim` IS FREE -- an out-of-range wire pads to the ZERO matrix, so the whole")
print("     channel is the zero map while `lowers` (an isSome guard) still passes.")
print("=" * 86)


def pad_u(dim_, n, M):
    """Faithful to Core/UnitarySem/GateMatricesAndPadding.lean:253-261 (else 0)."""
    if n < dim_:
        return kron_all([np.eye(1 << n), M, np.eye(1 << (dim_ - n - 1))])
    return np.zeros((1 << dim_, 1 << dim_), dtype=complex)


X = np.array([[0, 1], [1, 0]], dtype=complex)
small_dim = 4                    # models dim <= 900 with the shipped ctrl = 900
U_bad = pad_u(small_dim, 900, X)
rho_small = np.eye(1 << small_dim, dtype=complex) / (1 << small_dim)
out_bad = U_bad @ rho_small @ U_bad.conj().T
check("C4a pad_u at an out-of-range wire is the ZERO matrix", np.allclose(U_bad, 0.0))
check("C4b so the channel output is 0 and every band marginal vanishes",
      np.allclose(out_bad, 0.0) and np.allclose(band_marginal(out_bad, small_dim, 0, 2), 0.0),
      "`lowers` = isSome cannot see this; it guards `none`, not an off-device wire")

# ==================================================================================
print()
print("=" * 86)
print("C5.  THE PIN IS THE RIGHT TARGET -- the coherent two-register QFT read, applied")
print("     to the SAME observable, with three attributable negative controls.")
print("=" * 86)

P_pin = P_exponent                                   # coherent two-register read = the pin

# positive: the correct program read at the correct band
check("C5a positive control -- correct program, correct band, matches the pin",
      tvd(P_record_band, P_pin) < 1e-12, f"TVD = {tvd(P_record_band, P_pin):.2e}")

# negative 1: no QFT
check("C5b negative control 1 (QFT omitted) FAILS the pin",
      tvd(P_broken, P_pin) > 0.1, f"TVD = {tvd(P_broken, P_pin):.4f}")

# negative 2: wrong band (the shipped seam's band)
check("C5c negative control 2 (seam band [0,kctrl)) FAILS the pin",
      tvd(P_seam_band, P_pin) > 0.2, f"TVD = {tvd(P_seam_band, P_pin):.4f}")

# negative 3: an oracle that DROPS the second exponent (writes g^e1 only).  This is the
# shape a broken `mulInPlaceConst` uncompute produces: the B register never gets entangled.
# ⚠ A *uniform* corruption (multiplying every value by a constant) is NOT a usable negative
# control: it only relabels the target register and the control marginal is invariant under
# that.  Measured, TVD = 0.  Recorded because it would have looked like a passing test.
psi_bad = np.zeros(1 << dim, dtype=complex)
for e1 in range(1 << a):
    for e2 in range(1 << b):
        val = pow(g, e1, N) % N                              # e2 dropped
        idx = (e1 << (b + t)) | (e2 << t) | val
        psi_bad[idx] += 1.0
psi_bad /= np.linalg.norm(psi_bad)
rho_bad = U_read @ np.outer(psi_bad, psi_bad.conj()) @ U_read.conj().T
P_bad_oracle = band_marginal(rho_bad, dim, 0, a + b)
check("C5d negative control 3 (oracle drops the second exponent) FAILS the pin",
      tvd(P_bad_oracle, P_pin) > 0.1, f"TVD = {tvd(P_bad_oracle, P_pin):.4f}")

# and the control that does NOT work, recorded so nobody reuses it:
psi_scal = np.zeros(1 << dim, dtype=complex)
for e1 in range(1 << a):
    for e2 in range(1 << b):
        val = (pow(g, e1, N) * pow(x, e2, N) * 3) % N
        psi_scal[(e1 << (b + t)) | (e2 << t) | val] += 1.0
psi_scal /= np.linalg.norm(psi_scal)
rho_scal = U_read @ np.outer(psi_scal, psi_scal.conj()) @ U_read.conj().T
P_scal = band_marginal(rho_scal, dim, 0, a + b)
check("C5e ...and a UNIFORM target relabelling is INVISIBLE to the control read",
      tvd(P_scal, P_pin) < 1e-12,
      f"TVD = {tvd(P_scal, P_pin):.2e} -- so the pin does NOT constrain the target register")

# ==================================================================================
# ==================================================================================
print()
print("=" * 86)
print("C7.  THE PROPOSED REPAIR, VALIDATED BEFORE IT IS WRITTEN IN LEAN.")
print("     A band-[lo,lo+w) marginal is a SUM OF TOP-(lo+w) MARGINALS over the wires")
print("     above the band:   band(lo,w)[x]  =  SUM_z  topMarginal(lo+w)[z*2^w + x].")
print("     So the repair REUSES `partialMeasDensity` instead of adding a second observable,")
print("     and at lo = 0 it collapses to it definitionally.")
print("=" * 86)


def top_marginal(rho, dim, k):
    """exactly `partialMeasDensity (2^k) x rho` for x < 2^k."""
    return band_marginal(rho, dim, 0, k)


def band_via_top(rho, dim, lo, w):
    top = top_marginal(rho, dim, lo + w)
    out = np.zeros(1 << w)
    for z in range(1 << lo):
        for xx in range(1 << w):
            out[xx] += top[z * (1 << w) + xx]
    return out


ok_all, worst = True, 0.0
for (lo, w) in [(0, 2), (0, 4), (2, 2), (4, 4), (t, a + b), (1, 3), (3, 5)]:
    if lo + w > dim:
        continue
    direct = band_marginal(rho_shipped, dim, lo, w)
    viatop = band_via_top(rho_shipped, dim, lo, w)
    d = tvd(direct, viatop)
    worst = max(worst, d)
    ok_all = ok_all and d < 1e-12
check("C7a the sum-of-top-marginals identity holds at every (lo,w) tested",
      ok_all, f"worst TVD over 7 bands = {worst:.2e}")
check("C7b at lo = 0 it IS the seam's own observable (one-term sum)",
      tvd(band_via_top(rho_shipped, dim, 0, a + b), P_seam_band) < 1e-15,
      "so `progOutcomeDist` is the lo = 0 INSTANCE of the band family")
check("C7c and at the record offset it recovers the exponent read",
      tvd(band_via_top(rho_shipped, dim, t, a + b), P_exponent) < 1e-12,
      f"TVD = {tvd(band_via_top(rho_shipped, dim, t, a+b), P_exponent):.2e}")

print()
print("=" * 86)
print("C6.  WHAT A CORRECT OBLIGATION MUST SAY -- all four parameters closed off.")
print("=" * 86)
print("""  Pref   : PINNED to a run (the coherent two-register read), never a parameter.   [C2]
  rho    : required to be a STATE (psi != 0 / unit trace), never an arbitrary matrix. [C3]
  dim    : required to exceed every wire the program names (901 at fullEnvG).      [C4]
  band   : the EXPONENT RECORD band [recBase, recBase+nExp), NOT [0, kctrl).       [C1]

  ==> `partialMeasDensity` can only read the TOP wires, so the seam CANNOT express the
      correct band at all.  A band-OFFSET marginal is required; that is the spec repair,
      not a proof step.""")

print()
print("=" * 86)
if FAIL:
    print(f"RESULT: {len(FAIL)} CHECK(S) FAILED: {FAIL}")
    raise SystemExit(1)
print("RESULT: ALL CHECKS PASS.")
print("=" * 86)
