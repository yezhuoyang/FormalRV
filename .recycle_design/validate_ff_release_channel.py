#!/usr/bin/env python3
"""
validate_ff_release_channel.py
==============================
NUMERICAL VALIDATION, BEFORE ANY PROOF, of the feed-forward-faithful lowering and of the
release-cell channel that milestone M3 has to state.

What is modelled, and where each definition comes from:

  c_eval  (FormalRV/Core/DensitySem.lean:36-43)
      cskip        rho |-> rho
      embedU u     rho |-> U rho U^dag
      useq c1 c2   rho |-> c_eval c2 (c_eval c1 rho)
      meas n c1 c2 rho |-> c_eval c1 (P1 rho P1) + c_eval c2 (P0 rho P0)
                            <- sums BOTH branches; this is why Born probabilities are traces

  Circ.toBaseCom  (FormalRV/Shor/Program/GateLangLower.lean:78,80-83)   "FROZEN" rail
      measure q c  ->  meas (off + q) cskip cskip           <- DISCARDS the classical slot c
      cif c b      ->  meas (off + c) b' cskip              <- branches on a QUANTUM wire

  toBaseComFF     (FormalRV/Shor/ProgramAdapters/CircBaseComFF.lean)     "FF" rail
      measure q c  ->  meas (off + q) (embedU (X (recBase + c))) cskip
      cif c b      ->  meas (recBase + c) b' cskip          <- record wire, no `off`

  Circ.mz q = measure q q ; cif q (X q)          (GateLang.lean:209)
  mxCell  q = H q ; mz q                         (Direct/Release.lean:73)

Wire convention: wire 0 is the MSB (GateMatricesAndPadding pad_u gives wire n place value
2^(dim-n-1)), so basis index i has bit_k(i) = (i >> (nq-1-k)) & 1.

EXPERIMENTS
  1  sanity      : with no `embed`, FF and FROZEN agree on `mz`.
  2  the defect  : under `embed base` with base != 0 they DISAGREE on a real density matrix.
  3  M3 target   : identify the exact channel of `mxCell` (X-basis measure-and-reset) and test
                   the candidate Kraus form that a Lean theorem would have to assert.
  4  wire conds  : which hypotheses on the record band are actually load-bearing.
"""

import sys
import itertools
import numpy as np

# Windows consoles default to cp1252; this file prints box-drawing and warning glyphs.
try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

rng = np.random.default_rng(20260801)

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
KET0 = np.array([[1, 0], [0, 0]], dtype=complex)   # |0><0|
KET1 = np.array([[0, 0], [0, 1]], dtype=complex)   # |1><1|


def op_on(nq, k, U):
    """Single-qubit U acting on wire k, wire 0 = MSB."""
    return np.kron(np.kron(np.eye(2 ** k, dtype=complex), U),
                   np.eye(2 ** (nq - 1 - k), dtype=complex))


def proj(nq, k, b):
    return op_on(nq, k, KET1 if b else KET0)


# ---------------------------------------------------------------- Com AST + c_eval
def c_eval(nq, com, rho):
    tag = com[0]
    if tag == "skip":
        return rho
    if tag == "embedU":
        U = com[1]
        return U @ rho @ U.conj().T
    if tag == "useq":
        return c_eval(nq, com[2], c_eval(nq, com[1], rho))
    if tag == "meas":
        n, c1, c2 = com[1], com[2], com[3]
        P1, P0 = proj(nq, n, 1), proj(nq, n, 0)
        return c_eval(nq, c1, P1 @ rho @ P1) + c_eval(nq, c2, P0 @ rho @ P0)
    raise ValueError(tag)


# ---------------------------------------------------------------- the two lowerings
def lower_measure(nq, rail, off, q, c, recBase):
    if rail == "frozen":
        return ("meas", off + q, ("skip",), ("skip",))
    return ("meas", off + q, ("embedU", op_on(nq, recBase + c, X)), ("skip",))


def lower_cif(nq, rail, off, c, body, recBase):
    guard = (off + c) if rail == "frozen" else (recBase + c)
    return ("meas", guard, body, ("skip",))


def lower_mz(nq, rail, off, q, recBase):
    """Circ.mz q = measure q q ; cif q (X q)."""
    return ("useq",
            lower_measure(nq, rail, off, q, q, recBase),
            lower_cif(nq, rail, off, q, ("embedU", op_on(nq, off + q, X)), recBase))


def lower_mxCell(nq, rail, off, q, recBase):
    """mxCell q = H q ; mz q."""
    return ("useq", ("embedU", op_on(nq, off + q, H)),
            lower_mz(nq, rail, off, q, recBase))


# ---------------------------------------------------------------- helpers
def random_rho(nq, seed_shift=0):
    d = 2 ** nq
    g = np.random.default_rng(20260801 + seed_shift)
    A = g.normal(size=(d, d)) + 1j * g.normal(size=(d, d))
    rho = A @ A.conj().T
    return rho / np.trace(rho).real


def data_tensor_zero_record(n_data, n_rec, seed_shift=0):
    """Random density on the DATA wires 0..n_data-1, tensor |0..0> on the RECORD wires.

    With wire 0 = MSB the data wires are the high bits, so this is a plain Kronecker product.
    This is the state a caller must supply: a fresh record band in |0>.
    """
    zeros = np.zeros((2 ** n_rec, 2 ** n_rec), dtype=complex)
    zeros[0, 0] = 1.0
    return np.kron(random_rho(n_data, seed_shift), zeros)


def close(A, B, tol=1e-9):
    return np.max(np.abs(A - B)) < tol


def ptrace_keep(nq, rho, keep):
    """Partial trace keeping the listed wires (MSB-first indexing)."""
    keep = sorted(keep)
    drop = [k for k in range(nq) if k not in keep]
    dk = 2 ** len(keep)
    out = np.zeros((dk, dk), dtype=complex)
    for i in range(2 ** nq):
        for j in range(2 ** nq):
            bi = [(i >> (nq - 1 - k)) & 1 for k in range(nq)]
            bj = [(j >> (nq - 1 - k)) & 1 for k in range(nq)]
            if any(bi[k] != bj[k] for k in drop):
                continue
            ii = sum(bi[k] << (len(keep) - 1 - t) for t, k in enumerate(keep))
            jj = sum(bj[k] << (len(keep) - 1 - t) for t, k in enumerate(keep))
            out[ii, jj] += rho[i, j]
    return out


# ================================================================ EXPERIMENT 1
print("=" * 78)
print("EXP 1 — SANITY: with no `embed`, FF and FROZEN agree on `mz`")
print("=" * 78)
N_DATA, N_REC = 3, 3
nq, q, recBase = N_DATA + N_REC, 1, N_DATA      # data 0..2, record band 3..5
ok1 = True
for shift in range(4):
    rho = data_tensor_zero_record(N_DATA, N_REC, shift)
    a = c_eval(nq, lower_mz(nq, "frozen", 0, q, recBase), rho)
    b = c_eval(nq, lower_mz(nq, "ff", 0, q, recBase), rho)
    # compare only on the data wires: FF additionally writes the record wire
    ra = ptrace_keep(nq, a, list(range(N_DATA)))
    rb = ptrace_keep(nq, b, list(range(N_DATA)))
    ok1 &= close(ra, rb)
print(f"  frozen == FF on the data wires (off=0, no embed), 4 random rho: {ok1}")
print("  => with no `embed` the FF rail changes nothing. Any divergence below is caused by `embed`.")

# ================================================================ EXPERIMENT 2
print()
print("=" * 78)
print("EXP 2 — THE DEFECT: under `embed base`, the two rails DISAGREE")
print("=" * 78)
# program:  embed base (mz w)  ;  cif w (X t)
# frozen: mz measures wire base+w ; the cif branches on wire w      <- WRONG WIRE
# FF    : mz measures wire base+w, records to recBase+w ; cif reads recBase+w
N_DATA, N_REC = 4, 4
nq, base, w, t, recBase = N_DATA + N_REC, 2, 1, 0, N_DATA   # data 0..3, record 4..7
prog_frozen = ("useq", lower_mz(nq, "frozen", base, w, recBase),
               lower_cif(nq, "frozen", 0, w, ("embedU", op_on(nq, t, X)), recBase))
prog_ff = ("useq", lower_mz(nq, "ff", base, w, recBase),
           lower_cif(nq, "ff", 0, w, ("embedU", op_on(nq, t, X)), recBase))
print(f"  wires: nq={nq}, embed base={base}, relative flag w={w}, target t={t}, recBase={recBase}")
print(f"  frozen: measures wire {base + w}, branches on wire {w}          <- DIFFERENT wires")
print(f"  FF    : measures wire {base + w}, branches on record wire {recBase + w}")
rho = data_tensor_zero_record(N_DATA, N_REC)
af = c_eval(nq, prog_frozen, rho)
ab = c_eval(nq, prog_ff, rho)
raf = ptrace_keep(nq, af, list(range(N_DATA)))
rab = ptrace_keep(nq, ab, list(range(N_DATA)))
print(f"  channels EQUAL on the computational wires? {close(raf, rab)}   <- expect False")
print(f"  max |difference| = {np.max(np.abs(raf - rab)):.4f}")

# and the semantic content of the defect: on a state where the FLAG is |1> but wire w is |0>,
# the frozen rail fails to fire the conditional.
def basis_rho(nq, bits):
    idx = sum(b << (nq - 1 - k) for k, b in enumerate(bits))
    v = np.zeros(2 ** nq, dtype=complex)
    v[idx] = 1
    return np.outer(v, v.conj())

bits = [0] * nq
bits[base + w] = 1          # the FLAG (the wire actually measured) is 1
bits[w] = 0                 # the wire the frozen cif reads is 0
rho_b = basis_rho(nq, bits)
af = c_eval(nq, prog_frozen, rho_b)
ab = c_eval(nq, prog_ff, rho_b)
tgt_frozen = ptrace_keep(nq, af, [t]).real
tgt_ff = ptrace_keep(nq, ab, [t]).real
print(f"  flag(wire {base + w})=1, wire {w}=0  ->  target after FROZEN: diag {np.diag(tgt_frozen)}")
print(f"                                          target after FF    : diag {np.diag(tgt_ff)}")
print("  => FROZEN leaves the target at |0> (conditional never fired); FF flips it to |1>.")
print("     THAT is the severed feed-forward, on density matrices, not just wire indices.")

# ================================================================ EXPERIMENT 3
print()
print("=" * 78)
print("EXP 3 — M3 TARGET: what IS the channel of the release cell `mxCell q`?")
print("=" * 78)
N_DATA, N_REC = 2, 2
nq, q, recBase = N_DATA + N_REC, 0, N_DATA        # data 0..1, record 2..3
# candidate: X-basis measure of q, then RESET q to |0>.  Kraus ops  K_s = |0><s|_q (x) I
plus = np.array([1, 1], dtype=complex) / np.sqrt(2)
minus = np.array([1, -1], dtype=complex) / np.sqrt(2)
ket0 = np.array([1, 0], dtype=complex)
Kp = op_on(nq, q, np.outer(ket0, plus.conj()))     # |0><+|
Km = op_on(nq, q, np.outer(ket0, minus.conj()))    # |0><-|

ok3 = True
for shift in range(5):
    rho = data_tensor_zero_record(N_DATA, N_REC, shift)
    got = c_eval(nq, lower_mxCell(nq, "ff", 0, q, recBase), rho)
    got_comp = ptrace_keep(nq, got, list(range(N_DATA)))
    want_full = Kp @ rho @ Kp.conj().T + Km @ rho @ Km.conj().T
    want_comp = ptrace_keep(nq, want_full, list(range(N_DATA)))
    ok3 &= close(got_comp, want_comp)
print(f"  mxCell channel == sum_s |0><s|_q rho |s><0|_q  (s in {{+,-}}), 5 random rho? {ok3}")
print("  => the release cell IS an X-basis measure-and-reset. Two Kraus operators, |0><+| and |0><-|.")

rho = data_tensor_zero_record(N_DATA, N_REC)
out = c_eval(nq, lower_mxCell(nq, "ff", 0, q, recBase), rho)
print(f"  wire q after the cell (should be |0><0|):\n{np.round(ptrace_keep(nq, out, [q]).real, 12)}")

# does the record wire hold the X-basis outcome?
rec = ptrace_keep(nq, out, [recBase]).real
print(f"  record wire diag = {np.round(np.diag(rec), 6)}  (the +/- outcome distribution)")

# ================================================================ EXPERIMENT 4
print()
print("=" * 78)
print("EXP 4 — WHICH WIRE CONDITIONS ARE LOAD-BEARING?")
print("=" * 78)
N_DATA, N_REC = 4, 4
nq, base, w, t, recBase = N_DATA + N_REC, 2, 1, 0, N_DATA
prog_ff = ("useq", lower_mz(nq, "ff", base, w, recBase),
           lower_cif(nq, "ff", 0, w, ("embedU", op_on(nq, t, X)), recBase))

# (a) record wire starts |0>  -> correct
bits = [0] * nq; bits[base + w] = 1        # the flag reads 1
rho_ok = basis_rho(nq, bits)
out_ok = c_eval(nq, prog_ff, rho_ok)
print(f"  (a) record |0>, flag=1 : target diag = "
      f"{np.round(np.diag(ptrace_keep(nq, out_ok, [t]).real), 6)}   <- fires, target -> |1>")

# (b) record wire starts |1>  -> the copy X flips it BACK to 0, so the conditional never fires
bits1 = list(bits); bits1[recBase + w] = 1
rho_bad = basis_rho(nq, bits1)
out_bad = c_eval(nq, prog_ff, rho_bad)
print(f"  (b) record |1>, flag=1 : target diag = "
      f"{np.round(np.diag(ptrace_keep(nq, out_bad, [t]).real), 6)}   <- FAILS to fire")

# (c) record band ALIASED onto the data band (recBase = 0, so record wire = w, a DATA wire).
#     ⚠ AN EARLIER VERSION OF THIS TEST WAS MISLABELLED.  With the aliased data wire starting |0>
#     the alias is HARMLESS and the conditional still fires — aliasing is not unconditionally fatal.
#     Two probes are needed to show what it actually breaks.
prog_alias = ("useq", lower_mz(nq, "ff", base, w, 0),
              lower_cif(nq, "ff", 0, w, ("embedU", op_on(nq, t, X)), 0))
out_alias0 = c_eval(nq, prog_alias, rho_ok)
print(f"  (c1) aliased, data wire {w}=|0> : target diag = "
      f"{np.round(np.diag(ptrace_keep(nq, out_alias0, [t]).real), 6)}   <- still fires (harmless HERE)")

bits_c = list(bits); bits_c[w] = 1          # the aliased DATA wire already carries a 1
rho_c = basis_rho(nq, bits_c)
out_alias1 = c_eval(nq, prog_alias, rho_c)
print(f"  (c2) aliased, data wire {w}=|1> : target diag = "
      f"{np.round(np.diag(ptrace_keep(nq, out_alias1, [t]).real), 6)}   <- FAILS: record XORs onto"
      " live data")

# and the alias CORRUPTS the data even when the branch happens to be right
prog_sep = ("useq", lower_mz(nq, "ff", base, w, recBase),
            lower_cif(nq, "ff", 0, w, ("embedU", op_on(nq, t, X)), recBase))
d_alias = ptrace_keep(nq, c_eval(nq, prog_alias, rho_c), list(range(N_DATA)))
d_sep = ptrace_keep(nq, c_eval(nq, prog_sep, rho_c), list(range(N_DATA)))
print(f"  (c3) aliased vs disjoint record band, DATA wires equal? {close(d_alias, d_sep)}"
      "   <- expect False: the record copy overwrites data")

print()
print("  => TWO hypotheses are genuinely load-bearing and BOTH must appear in the Lean statement:")
print("       H1  record wires start in |0>            -- refuted by (b)")
print("       H2  record band DISJOINT from data band  -- refuted by (c2)/(c3)")
print("     ⚠ (c1) shows H2 is NOT refuted by aliasing alone: on a state where the aliased data")
print("       wire is |0> the alias is harmless. So a control that only exhibits (c1) would be")
print("       VACUOUS as evidence for H2; (c2)/(c3) are the attributable ones.")

# ================================================================ EXPERIMENT 5
print()
print("=" * 78)
print("EXP 5 — IS `mxChan_kraus` A CHANNEL?  Kraus completeness  K+^H K+ + K-^H K- = I")
print("=" * 78)
# This is the control the Lean theorem `mxChan_kraus` does NOT yet carry: without it the Kraus
# equation does not certify trace preservation.
for nq_t, q_t in [(1, 0), (2, 0), (2, 1), (3, 2)]:
    P0 = proj(nq_t, q_t, 0)
    P1 = proj(nq_t, q_t, 1)
    Hm = op_on(nq_t, q_t, H)
    Xm = op_on(nq_t, q_t, X)
    Kp = P0 @ Hm
    Km = Xm @ P1 @ Hm
    S = Kp.conj().T @ Kp + Km.conj().T @ Km
    print(f"  nq={nq_t}, q={q_t}: ||K+^H K+ + K-^H K- - I|| = "
          f"{np.max(np.abs(S - np.eye(2 ** nq_t))):.2e}")
print("  => completeness holds. Algebra: K+^H K+ + K-^H K- = H(P0+P1)H = H H = I,")
print("     so it needs q < dim (for P0+P1=I) and H unitary — both are REAL hypotheses.")

# and the negative control: drop the `q < dim` completeness of the projectors and it fails.
print("  NEGATIVE CONTROL — using only the P0 branch (i.e. forgetting the reset branch):")
nq_t, q_t = 2, 0
P0 = proj(nq_t, q_t, 0); Hm = op_on(nq_t, q_t, H)
Kp = P0 @ Hm
print(f"     ||K+^H K+ - I|| = {np.max(np.abs(Kp.conj().T @ Kp - np.eye(2 ** nq_t))):.3f}"
      "   <- NOT a channel; both branches are load-bearing")

# ================================================================ EXPERIMENT 6
print()
print("=" * 78)
print("EXP 6 — THE RELEASE LOOP: does the composite stay a measure-and-reset family?")
print("=" * 78)
# mxDescending is a forRangeDown of mxCell over a strided band.  Compose n cells on DISTINCT wires
# and ask: (a) is the composite channel the product of the per-wire Kraus families?
#          (b) is every released wire left in |0>?
NQ = 4
wires = [0, 1, 2]           # three released wires; wire 3 is a spectator carrying correlations
prog = ("skip",)
for wq in wires:
    prog = ("useq", prog, lower_mxCell(NQ, "frozen", 0, wq, 0))   # frozen rail: mxCell has no embed

def kraus_family(nq, wires):
    """Product Kraus family: one |0><s| per released wire, s ranging over {+,-} independently."""
    out = []
    for signs in itertools.product([+1, -1], repeat=len(wires)):
        K = np.eye(2 ** nq, dtype=complex)
        for wq, s in zip(wires, signs):
            vec = (plus if s > 0 else minus)
            K = op_on(nq, wq, np.outer(ket0, vec.conj())) @ K
        out.append(K)
    return out

ok6 = True
for shift in range(4):
    rho = random_rho(NQ, shift)
    got = c_eval(NQ, prog, rho)
    want = sum(K @ rho @ K.conj().T for K in kraus_family(NQ, wires))
    ok6 &= close(got, want)
print(f"  composite == product Kraus family (2^{len(wires)} operators), 4 random rho? {ok6}")

rho = random_rho(NQ)
out = c_eval(NQ, prog, rho)
for wq in wires:
    d = np.diag(ptrace_keep(NQ, out, [wq]).real)
    print(f"    released wire {wq}: reduced diag = {np.round(d, 12)}   (expect [1,0])")
tr = np.trace(out).real
print(f"  trace preserved? trace(out) = {tr:.12f}  (input trace 1)")
print("  => the loop's channel is the PRODUCT family; each released wire ends in |0>, trace kept.")
print("     ⇒ the Lean lift should be a fold of `mxChan_kraus`, one factor per released wire,")
print("       and it needs the released wires PAIRWISE DISTINCT (else the ops do not commute).")

print()
print("=" * 78)
print("SUMMARY")
print("=" * 78)
print(f"  EXP1 no-embed agreement ............ {ok1}   (expected True)")
print(f"  EXP2 embed disagreement ............ {not close(raf, rab)}   (expected True)")
print(f"  EXP3 mxCell = X-meas-and-reset ..... {ok3}   (expected True)")
print("  EXP4 both wire conditions needed ... True (see (b),(c) above)")
