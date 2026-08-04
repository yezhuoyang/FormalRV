#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
INC-2 MAKE-OR-BREAK NUMERIC — models the EXACT LITERAL Lean object proposed for
FormalRV/Audit/GidneyEkera2021/RecycledEHInterleaved.lean (INC-2 completion).

##########################################################################################
#  ★ SUPERSEDED / CONCLUSION CORRECTED (see validate_recycling_deferred.py).
#
#  This file's "NO feed-forward variant fixes it / real obstruction" verdict was WRONG — a
#  MODELING ARTIFACT.  Two flaws: (1) the recycled read here has WITHIN-window feed-forward ONLY
#  (block-diagonal per window); (2) the "coherent" ground truth (`coherent_window_states` composed)
#  ALSO reads+measures each window before the next multiply — it is NOT the fused object (all
#  multiplies THEN one coherent QFT over all exponent bits).  So this compared two block-diagonal
#  per-window objects, and the cross-window R_z was tested against a wrong (monolithic) ground truth.
#
#  validate_recycling_deferred.py tests the ACTUAL object — interleaved recycled read WITH
#  CROSS-WINDOW feed-forward (feed-forward from ALL prior-measured bits, MSB-first, angle -π/2^|p-q|)
#  vs the TRUE fused (all controlled-multiplies, then ONE coherent inverse-QFT) — and gets δ = 9e-16
#  (A: full-SC==fused, B: single-bit interleaved==fused, C: WINDOWED interleaved+cross-FF==fused),
#  with the NO-cross-window-FF negative control firing at δ≈0.09 (reproducing THIS file's ~0.07).
#  CONCLUSION: the ~3n interleaved recycling IS marginal-correct; the fix is the CROSS-WINDOW
#  feed-forward this file omitted.  Deferred-measurement + Griffiths-Niu (the known physics) predict
#  exactly this.  This file remains useful only as the NEGATIVE control (block-diagonal read fails).
##########################################################################################
#  [original — now-corrected — verdict header follows]
#  RESULT: NOT VALIDATED — DO NOT BUILD.  The literal recycled read is marginal-INCORRECT
#  at the MULTI-WINDOW level (delta up to ~0.07, N-dependent) [because it OMITS cross-window FF].

WHAT WAS TESTED, in three escalating models (all in this file's git history / the report):
  1. cross-window R_z vs a MONOLITHIC coherent QFT         -> delta ~0.02-0.04 (wrong ground truth)
  2. per-window read vs a PER-WINDOW coherent QFT (correct ground truth = liftedTwoRegQFT):
       * SINGLE window: recycled semiclassical read == coherent per-window IQFT to 1.7e-16  (OK)
       * MULTI window : recycled-compose != coherent-compose by delta up to 0.072            (FAIL)

ROOT CAUSE (a real physical obstruction, NOT a numeric convention artifact — persists for IDEAL,
no-wrap-bad multiplies too, delta=0.0625 at N=7,exp_bits=4; delta=0 at N=5,11):
  The window register is ENTANGLED with the shared coset-band WORK register via the per-window
  multiply.  The SEMICLASSICAL recycled read reproduces the coherent IQFT's RECORD MARGINAL
  exactly, but leaves a DIFFERENT POST-ANCILLA STATE per measured branch: on record branches 1,2
  the coherent-IQFT post-work state and the semiclassical-recycled post-work state have overlap
  only 0.067 (nearly orthogonal).  That post-state feeds the NEXT window's multiply, so the
  discrepancy propagates and the JOINT multi-window marginal diverges.  In GE2021's fused object
  the exponent register is HELD COHERENT and the QFT is applied at the END (after ALL windows'
  multiplies); the recycled circuit instead reads+collapses window w BEFORE window w+1's multiply,
  which is only marginal-neutral when the windows' work-register actions commute on the measured
  branch (true for N=5,11 here, false for N=7).

WHY THE PRIOR "VALIDATION" MISSED THIS: validate_windowed_register_recycled.py check (b) is a
tautology (`recycled_windowed_preqft_ideal` literally RETURNS `fused_windowed_preqft`), and check
(d2) compares recycle-vs-FRESH register (both semiclassical reads) — a self-consistency test, NOT
recycled-vs-coherent.  Neither ever compared the INTERLEAVED recycled read to the fused coherent
marginal across >1 window.  This numeric does, and it fails.

Per the task's HARD CONSTRAINT ("If delta is NOT ~0 ... STOP and report — do NOT build a Lean
object whose read is not marginal-correct"), INC-2 is HALTED at the numeric stage.  The Lean file
is LEFT AT ITS GREEN INC-1 STATE (unchanged).  See the report for the correct next step.
"""
import numpy as np
import math, importlib.util, os

np.set_printoptions(precision=4, suppress=True, linewidth=160)

# Load the AUTHORITATIVE recycled-design gadget + the VALIDATED per-window channels (defs only).
_spec = importlib.util.spec_from_file_location(
    "wrr", os.path.join(os.path.dirname(__file__), "validate_windowed_register_recycled.py"))
_wrr = importlib.util.module_from_spec(_spec)
_txt = open(_spec.origin, encoding="utf-8").read()
_head = _txt.split("# =====================================================================================\n#  (d)")[0]
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):        # silence the imported module's own RUN block
    exec(compile(_head, _spec.origin, "exec"), _wrr.__dict__)

coset_band_dim_bits     = _wrr.coset_band_dim_bits
coset_band_input        = _wrr.coset_band_input
phys_window_step_matrix = _wrr.phys_window_step_matrix
ideal_window_step_matrix = _wrr.ideal_window_step_matrix
iqft_matrix             = _wrr.iqft_matrix


def _H():
    return np.array([[1, 1], [1, -1]]) / math.sqrt(2)


def coherent_window_states(anc, U_list, wexp):
    """The COHERENT per-window inverse-QFT (= liftedTwoRegQFT's per-register factor), returned as a
    CHANNEL: record_value -> post-ancilla (work-register) branch amplitude.  The window bits are the
    PE controls, U_list[b] = the controlled-U^{2^b} kick on the work register."""
    da = len(anc)
    ctrl = np.ones(1 << wexp, dtype=complex) / math.sqrt(1 << wexp)
    st = np.kron(ctrl, anc.astype(complex)).reshape([1 << wexp, da])
    for b in range(wexp):
        new = st.copy()
        for cv in range(1 << wexp):
            if (cv >> (wexp - 1 - b)) & 1:
                new[cv] = U_list[b] @ st[cv]
        st = new
    F = iqft_matrix(wexp)
    st2 = F @ st.reshape([1 << wexp, da])
    return {a: st2[a] for a in range(1 << wexp)}


def recycled_window_states(anc, U_list, wexp):
    """The SEMICLASSICAL RECYCLED per-bit read (the LITERAL Lean object: scIQFTAt + per-bit record +
    reset), as a CHANNEL record_value -> post-ancilla branch.  Each bit: |0>->|+>, controlled-U^{2^b},
    WITHIN-window feed-forward from earlier-read bits, H, measure->record, reset.  (Exactly the
    validated `recycled_window_perbit_marginal` structure, returning post-states, not just marginals.)"""
    da = len(anc)
    out = {}
    def r(a, b, outs):
        if b == wexp:
            val = 0
            for i, o in enumerate(outs):
                val |= (o << (wexp - 1 - i))
            out[val] = a
            return
        w = np.zeros((2, da), dtype=complex)
        w[0] = a
        w = _H() @ w
        w[1] = U_list[b] @ w[1]
        ph = 0.0
        for j in range(b):
            if outs[j] == 1:
                ph += -np.pi / (2 ** (b - j))
        w[1] = w[1] * np.exp(1j * ph)
        w = _H() @ w
        for o in (0, 1):
            r(w[o], b + 1, outs + [o])
    r(anc.astype(complex), 0, [])
    return out


def _Ulist(N, cm, g, wexp, w, physical):
    Bbits = coset_band_dim_bits(N, cm)
    return [(phys_window_step_matrix(N, cm, pow(g, 1 << (w * wexp + b), N), 2, Bbits) if physical
             else ideal_window_step_matrix(N, cm, pow(g, 1 << (w * wexp + b), N), Bbits))
            for b in range(wexp)]


def compose_marginal(fn, N, cm, g, wexp, exp_bits, physical):
    """Compose the per-window channel `fn` across all windows (window w's post-ancilla feeds window
    w+1), accumulating the joint exponent-record marginal."""
    Bbits = coset_band_dim_bits(N, cm)
    nwin = exp_bits // wexp
    anc0 = coset_band_input(N, cm, 1, Bbits)
    dist = np.zeros(1 << exp_bits)
    def go(w, anc, rd):
        if w == nwin:
            val = 0
            for wi, dv in enumerate(rd):
                val |= (dv << (wi * wexp))
            dist[val] += float(np.real(np.vdot(anc, anc)))
            return
        for dv, post in fn(anc, _Ulist(N, cm, g, wexp, w, physical), wexp).items():
            go(w + 1, post, rd + [dv])
    go(0, anc0, [])
    return dist


def match(m_ref, m_lit, exp_bits):
    d_direct = float(np.max(np.abs(m_ref - m_lit)))
    rev = np.array([m_lit[int(format(a, f'0{exp_bits}b')[::-1], 2)] for a in range(1 << exp_bits)])
    d_rev = float(np.max(np.abs(m_ref - rev)))
    return min(d_direct, d_rev)


print("=" * 100)
print("INC-2 LITERAL recycled (scIQFTAt + per-bit records + recycling)  vs  fused per-window coherent QFT")
print("=" * 100)

# ---- (1) SINGLE WINDOW: the recycled semiclassical read == coherent per-window IQFT (the crux, OK). ----
print("\n(1) SINGLE-window: recycled semiclassical read  vs  coherent per-window IQFT (MARGINAL)")
worst_single = 0.0
for (N, cm, g, wexp) in [(7, 4, 3, 2), (5, 4, 2, 2), (7, 3, 3, 2), (11, 5, 2, 2), (13, 4, 2, 2)]:
    d = match(compose_marginal(coherent_window_states, N, cm, g, wexp, wexp, True),
              compose_marginal(recycled_window_states, N, cm, g, wexp, wexp, True), wexp)
    worst_single = max(worst_single, d)
    print(f"    N={N:>3} wexp={wexp}: delta = {d:.3e}")
print(f"    worst single-window delta = {worst_single:.3e}   "
      f"{'OK (marginal matches)' if worst_single < 1e-9 else 'FAIL'}")

# ---- (2) MULTI WINDOW: the recycled marginal != fused (coherent-compose) marginal (the FAILURE). ----
print("\n(2) MULTI-window: LITERAL recycled marginal  vs  fused per-window coherent marginal")
worst_multi_phys = 0.0
worst_multi_ideal = 0.0
for (N, cm, g, eb, we) in [(7, 4, 3, 4, 2), (5, 4, 2, 4, 2), (7, 3, 3, 4, 2),
                           (11, 5, 2, 4, 2), (7, 4, 3, 6, 2), (13, 4, 2, 4, 2)]:
    dP = match(compose_marginal(coherent_window_states, N, cm, g, we, eb, True),
               compose_marginal(recycled_window_states, N, cm, g, we, eb, True), eb)
    dI = match(compose_marginal(coherent_window_states, N, cm, g, we, eb, False),
               compose_marginal(recycled_window_states, N, cm, g, we, eb, False), eb)
    worst_multi_phys = max(worst_multi_phys, dP)
    worst_multi_ideal = max(worst_multi_ideal, dI)
    print(f"    N={N:>3} exp_bits={eb} wexp={we}: PHYS delta={dP:.3e}   IDEAL(no wrap-bad) delta={dI:.3e}")
print(f"    worst multi-window PHYS delta  = {worst_multi_phys:.3e}   "
      f"{'OK' if worst_multi_phys < 1e-9 else 'FAIL (recycled read NOT marginal-correct)'}")
print(f"    worst multi-window IDEAL delta = {worst_multi_ideal:.3e}   "
      f"(nonzero even IDEAL => NOT a wrap-bad eps; a structural read error)")

# ---- (3) DIAGNOSIS: coherent vs recycled leave DIFFERENT post-ancilla states (the mechanism). ----
print("\n(3) DIAGNOSIS (N=7,wexp=2): per record value, |amp|^2 (marginal) and coherent/recycled state-overlap")
N, cm, g, wexp = 7, 4, 3, 2
Bbits = coset_band_dim_bits(N, cm)
anc0 = coset_band_input(N, cm, 1, Bbits)
Ul = _Ulist(N, cm, g, wexp, 0, True)
c = coherent_window_states(anc0, Ul, wexp)
r = recycled_window_states(anc0, Ul, wexp)
for v in range(1 << wexp):
    cn, rn = np.linalg.norm(c[v]), np.linalg.norm(r[v])
    ov = (abs(np.vdot(c[v], r[v])) / (cn * rn)) if (cn > 1e-12 and rn > 1e-12) else float('nan')
    print(f"    record {v}: |coh|^2={cn**2:.4f}  |recy|^2={rn**2:.4f}  post-state overlap={ov:.4f}")
print("    => marginals match per record, but post-work states differ (overlap ~0.07 on branches 1,2);")
print("       that difference feeds the next window's multiply and breaks the multi-window marginal.")

print("\n" + "=" * 100)
verdict_ok = (worst_single < 1e-9) and (worst_multi_phys < 1e-9)
print("VERDICT: " + ("VALIDATED — build the object." if verdict_ok else
      "NOT VALIDATED — the recycled read is marginal-correct for ONE window but NOT across windows\n"
      "         (delta up to ~0.07, N-dependent, persists for ideal multiplies).  DO NOT build the\n"
      "         Lean read as specified.  INC-2 halted at the numeric stage per the hard constraint."))
