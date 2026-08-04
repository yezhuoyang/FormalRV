#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
NUMERICAL VALIDATION of the PAPER'S EXACT measured lookup-add-unlookup circuit
(Gidney-Ekera 2019/2021, arXiv:1905.09749) at the AMPLITUDE (coherent) level.

Paper construction (main.tex:591-597, 712, 769-794):
  lookup-add =  (1) Babbush QROM READ   : word := T[addr]            (2^g Toffoli)
                (2) Cuccaro ADD          : acc  += word              (2n Toffoli)
                (3) MEASUREMENT-BASED UNLOOKUP (Berry19 appx C):
                      X-measure the word register (measure away n qubits),
                      then a classically-controlled PHASE FIXUP keyed on ~sqrt(2^g)
                      address bits (select-swap phase lookup), cost 2*sqrt(2^g).
                    Net: word -> |0...0>, acc = acc + T[addr], ADDRESS SUPERPOSITION
                    PRESERVED (coherent).

Repo objects this mirrors (do NOT modify; read only):
  FormalRV/Shor/MeasuredLookupUncompute.lean  measWordUncompute / measBitUncompute:
      per WORD QUBIT q (increasing j):  H q ; meas q (P j ; X q) skip
      i.e. Hadamard-rotate word qubit q, measure in Z (== X-basis measure of the
      original qubit), on outcome 1 apply phase fixup P j then X q to release |0>.
      P j is DIAGONAL with phase (-1)^(phi j f), phi j f = (T (decAddr f)).testBit j
      -- a PER-BIT phase keyed on the ADDRESS ONLY (word-independent).
  FormalRV/Arithmetic/Phaseup/PhaseupCorrectness.lean measWordUncompute_phaseup:
      the concrete P j = phaseup ... realizes exactly that per-bit table phase.
  measWordUncompute_perfect / _qrom:
      c_eval (measWordUncompute ...) (psi psi^H) = psi' psi'^H,   psi' = word cleared,
      coefficients alpha_i intact -> PERFECT word clear on the lookup-computed family.

This script builds the FULL coherent instance in numpy and checks:
  (1) READ  (2) ADD  (3) X-measure unlookup + per-bit phaseup, over ALL 2^n outcomes
  (4) CONTRAST vs Z-basis measure (mzList) -> collapses the address superposition
  (5) COUNT vs estimate_costs.py:291-303 and the RSA-2048 2.58e9 headline.
"""
import numpy as np
import itertools, math, cmath

np.set_printoptions(precision=4, suppress=True, linewidth=140)

# ============================================================================
# Register layout (little qumap: state indexed by (addr, acc, word))
#   addr : g   qubits (address, in superposition)
#   acc  : bits qubits (accumulator)
#   word : W   qubits (lookup output register, W = bits so T[a] fits in acc)
# We keep the anc register implicit (clean, |0>): the repo's phaseup uses
# clean AND-ladder / one-hot ancillas, and measWordUncompute_perfect requires
# and RESTORES them, so they factor out of the data-level channel.
# ============================================================================

def build_instance(g, bits, seed=0):
    rng = np.random.default_rng(seed)
    T = [int(rng.integers(0, 2**bits)) for _ in range(2**g)]   # table T: Fin(2^g) -> Fin(2^bits)
    return T

def idx(a, acc, w, bits, W):
    """flatten (addr a, acc, word w) -> basis index, word is LOW bits."""
    return (a << (bits + W)) | (acc << W) | w

def unpack(k, g, bits, W):
    w  = k & ((1 << W) - 1)
    acc = (k >> W) & ((1 << bits) - 1)
    a  = (k >> (W + bits)) & ((1 << g) - 1)
    return a, acc, w

def initial_state(alpha, g, bits, W):
    """sum_a alpha[a] |a> |acc0=0> |word=0>."""
    dim = 2**(g + bits + W)
    psi = np.zeros(dim, dtype=complex)
    acc0 = 0
    for a in range(2**g):
        psi[idx(a, acc0, 0, bits, W)] = alpha[a]
    return psi

# --- Step 1: coherent QROM READ  word ^= T[addr] --------------------------
def step_read(psi, T, g, bits, W):
    dim = len(psi); out = np.zeros(dim, dtype=complex)
    for k in range(dim):
        if psi[k] == 0: continue
        a, acc, w = unpack(k, g, bits, W)
        w2 = w ^ T[a]                      # XOR the table value into the (|0>) word
        out[idx(a, acc, w2, bits, W)] += psi[k]
    return out

# --- Step 2: Cuccaro ADD  acc += word (mod 2^bits) ------------------------
def step_add(psi, g, bits, W):
    dim = len(psi); out = np.zeros(dim, dtype=complex)
    for k in range(dim):
        if psi[k] == 0: continue
        a, acc, w = unpack(k, g, bits, W)
        acc2 = (acc + w) % (2**bits)
        out[idx(a, acc2, w, bits, W)] += psi[k]
    return out

# --- Step 3a: X-basis measurement of the WHOLE word register --------------
# Model as: apply H to every word qubit, project onto |m> (Z-outcome m) on the
# word, renormalize. This is EXACTLY the repo's per-qubit  H q ; meas q ...
# composed over all word qubits. Outcome m in {0,..,2^W-1}, each prob (1/2^W).
def xmeasure_word_project(psi, m, g, bits, W):
    """Return (post-projection UNNORMALIZED state, prob) for X-outcome bitstring m."""
    dim = len(psi); out = np.zeros(dim, dtype=complex)
    Hfac = 1.0 / math.sqrt(2.0**W)     # <m| H^{⊗W} |w> = (-1)^(m·w) / 2^{W/2}
    for k in range(dim):
        if psi[k] == 0: continue
        a, acc, w = unpack(k, g, bits, W)
        phase = (-1.0)**(bin(m & w).count("1"))       # (-1)^(m . w)
        # after H^W and projecting word onto |m>, word collapses to |m>
        out[idx(a, acc, m, bits, W)] += psi[k] * phase * Hfac
    prob = float(np.vdot(out, out).real)
    return out, prob

# --- Step 3b: classically-controlled PHASE FIXUP  (-1)^(m . T[addr]) -------
# This is the repo's per-bit  phaseup:  for the X-outcome m, cancel the phase
# by applying diagonal phase (-1)^(m . T[addr]) keyed on the ADDRESS.
def phase_fixup(psi, m, T, g, bits, W):
    dim = len(psi); out = np.zeros(dim, dtype=complex)
    for k in range(dim):
        if psi[k] == 0: continue
        a, acc, w = unpack(k, g, bits, W)
        phase = (-1.0)**(bin(m & T[a]).count("1"))    # (-1)^(m . T[addr])
        out[idx(a, acc, w, bits, W)] += psi[k] * phase
    return out

# --- Step 3c: release word as |0> (X q on the |1> qubits / discard |m>) ----
# After fixup the word is a product |m>; the repo's X q resets it. At the data
# level this is "set word bits to 0". We fold it into a relabel.
def release_word_to_zero(psi, g, bits, W):
    dim = len(psi); out = np.zeros(dim, dtype=complex)
    for k in range(dim):
        if psi[k] == 0: continue
        a, acc, w = unpack(k, g, bits, W)
        out[idx(a, acc, 0, bits, W)] += psi[k]   # word -> 0
    return out

# --- WRONG version: Z-basis measurement of the word (mzList) --------------
def zmeasure_word_project(psi, m, g, bits, W):
    """Project word register onto Z-basis outcome m (the value stored). Unnormalized."""
    dim = len(psi); out = np.zeros(dim, dtype=complex)
    for k in range(dim):
        if psi[k] == 0: continue
        a, acc, w = unpack(k, g, bits, W)
        if w == m:
            out[k] += psi[k]
    prob = float(np.vdot(out, out).real)
    return out, prob


def target_state(alpha, T, g, bits, W):
    """The deterministic net target: sum_a alpha[a] |a> |acc0 + T[a]> |word=0>."""
    dim = 2**(g + bits + W); out = np.zeros(dim, dtype=complex)
    acc0 = 0
    for a in range(2**g):
        acc2 = (acc0 + T[a]) % (2**bits)
        out[idx(a, acc2, 0, bits, W)] += alpha[a]
    return out


def density(psi):
    return np.outer(psi, psi.conj())


# ============================================================================
# PART 1-3: coherent correctness of the PAPER's measured unlookup
# ============================================================================
def run_coherent(g, bits, seed=0, verbose=True):
    W = bits                      # word register holds a bits-wide table value
    T = build_instance(g, bits, seed=seed)
    # a NON-uniform, complex superposition over addresses (a real coherent test):
    rng = np.random.default_rng(1000 + seed)
    raw = rng.normal(size=2**g) + 1j*rng.normal(size=2**g)
    alpha = raw / np.linalg.norm(raw)

    psi0 = initial_state(alpha, g, bits, W)
    psi_read = step_read(psi0, T, g, bits, W)
    psi_add  = step_add(psi_read, g, bits, W)

    tgt = target_state(alpha, T, g, bits, W)

    # For EVERY X-measurement outcome m: project, fixup, release, renormalize;
    # the fixed-up DATA state must equal the target up to GLOBAL PHASE.
    max_err = 0.0
    prob_sum = 0.0
    density_accum = np.zeros((len(psi0), len(psi0)), dtype=complex)
    worst_m = None
    for m in range(2**W):
        post, prob = xmeasure_word_project(psi_add, m, g, bits, W)
        prob_sum += prob
        if prob < 1e-14:
            continue
        fixed = phase_fixup(post, m, T, g, bits, W)
        released = release_word_to_zero(fixed, g, bits, W)
        # renormalize this branch's state to unit norm for global-phase compare
        nrm = np.linalg.norm(released)
        released_n = released / nrm
        # global-phase-invariant INFIDELITY to the (normalized) target
        # (1 - |<tgt|out>|^2); this is the sound state-distance metric here.
        ov = np.vdot(tgt/np.linalg.norm(tgt), released_n)
        err = max(0.0, 1.0 - abs(ov)**2)
        if err > max_err:
            max_err = err; worst_m = m
        # accumulate the density (channel = sum over outcomes of prob * |branch><branch|)
        density_accum += density(released)   # released already carries sqrt(prob) weight

    # channel output density vs target density
    rho_target = density(tgt)
    dens_err = np.max(np.abs(density_accum - rho_target))

    verdict = (max_err < 1e-12) and (dens_err < 1e-12) and (abs(prob_sum - 1.0) < 1e-12)
    if verbose:
        print(f"  [g={g}, bits={bits}, W={W}, seed={seed}]  T = {T}")
        print(f"    #X-outcomes checked = {2**W}   sum of branch probs = {prob_sum:.12f}")
        print(f"    max per-outcome infidelity 1-|<tgt|out>|^2 = {max_err:.3e}  (worst m={worst_m})")
        print(f"    channel density  ||rho_out - rho_target||_inf = {dens_err:.3e}")
        print(f"    VERDICT: {'PASS (deterministic coherent add + perfect word clear)' if verdict else 'FAIL'}")
    return verdict, max_err, dens_err


# ============================================================================
# PART 4: the WRONG Z-basis measure (mzList) collapses the address superposition
# ============================================================================
def run_zmeasure_contrast(g, bits, seed=0, verbose=True):
    W = bits
    T = build_instance(g, bits, seed=seed)
    rng = np.random.default_rng(2000 + seed)
    raw = rng.normal(size=2**g) + 1j*rng.normal(size=2**g)
    alpha = raw / np.linalg.norm(raw)

    psi0 = initial_state(alpha, g, bits, W)
    psi_add = step_add(step_read(psi0, T, g, bits, W), g, bits, W)

    # Z-measure word -> the channel output is a MIXTURE over outcomes m = T[a] value.
    rho_out = np.zeros((len(psi0), len(psi0)), dtype=complex)
    for m in range(2**W):
        post, prob = zmeasure_word_project(psi_add, m, g, bits, W)
        if prob < 1e-14: continue
        # after learning word=m, release word to |0> (best case)
        released = release_word_to_zero(post, g, bits, W)
        rho_out += density(released)

    tgt = target_state(alpha, T, g, bits, W)
    rho_target = density(tgt)

    dens_err = np.max(np.abs(rho_out - rho_target))
    purity_out = float(np.trace(rho_out @ rho_out).real)
    purity_tgt = float(np.trace(rho_target @ rho_target).real)

    # It collapses IFF two distinct addresses share a table value (so measuring
    # word=m fails to resolve which address) OR more precisely: coherences between
    # addresses with DIFFERENT T-values are destroyed.
    distinct_vals = len(set(T))
    collapses = dens_err > 1e-9
    if verbose:
        print(f"  [g={g}, bits={bits}, seed={seed}]  T = {T}  (#distinct values = {distinct_vals}/{2**g})")
        print(f"    Z-measure channel  ||rho_out - rho_target||_inf = {dens_err:.3e}")
        print(f"    purity(out) = {purity_out:.6f}   purity(target) = {purity_tgt:.6f}   (1.0 = pure)")
        print(f"    VERDICT: {'COLLAPSES (address superposition destroyed -> mzList is VALUE-ONLY)' if collapses else 'stays pure'}")
    return collapses, dens_err, purity_out


# ============================================================================
# PART 5: COUNT validation  (mirror estimate_costs.py:291-303)
# ============================================================================
def per_lookup_counts(g_exp, g_mul, bits_n):
    """Per lookup-add Toffoli terms, exactly as estimate_costs.py."""
    g = g_exp + g_mul
    lookup_depth   = 2**g - 1                  # :292  Babbush READ
    unlookup_depth = 2 * math.sqrt(lookup_depth)  # :293  measured UNLOOKUP (sqrt-cheap)
    adder          = 2 * bits_n                 # :291 (piece_len*2-1 ~ 2n) Cuccaro ADD
    return lookup_depth, adder, unlookup_depth

def rsa2048_total():
    """Reproduce estimate_costs.py tof_count (:301-303) at the paper's eh_rsa schedule."""
    n = 2048
    delta = 20
    m = math.ceil(n/2) - 1          # 1023
    l = m - delta                   # 1003
    n_e = m + 2*l                   # 3029
    # The paper OPTIMIZES over windows; the reported headline row uses g_exp=g_mul=5
    # (memory: "g_exp=g_mul=5"). Reproduce the tof_count formula at a representative
    # schedule and confirm it lands at ~0.3 n^3 = 2.58e9.
    results = {}
    for (exp_w, mul_w, runway_sep, dev_pad) in [(5,5,1024,6), (5,5,2048,5), (4,4,1024,6), (6,5,1024,6)]:
        piece_count = math.ceil(n / runway_sep)
        piece_len   = runway_sep + dev_pad
        mul_in_bits = n + dev_pad + 2
        inner_loop_count = math.ceil(n_e * 2 * mul_in_bits / (exp_w * mul_w))
        adder_depth    = piece_len * 2 - 1
        lookup_depth   = 2**(exp_w + mul_w) - 1
        unlookup_depth = 2 * math.sqrt(lookup_depth)
        tof = (adder_depth * piece_count + lookup_depth + unlookup_depth) * inner_loop_count
        results[(exp_w,mul_w,runway_sep,dev_pad)] = (tof, inner_loop_count, adder_depth,
                                                     lookup_depth, unlookup_depth, piece_count)
    return results, (n, n_e, m, l)


def print_part5():
    print("PART 5 -- TOFFOLI COUNT  (estimate_costs.py:291-303)")
    print("-"*72)
    print("  Per lookup-add terms (g = g_exp + g_mul):")
    for (ge, gm, bn) in [(2,0,3),(2,2,4),(3,3,4),(5,5,2048)]:
        g = ge+gm
        lk, add, ulk = per_lookup_counts(ge, gm, bn)
        rev_double = 2*(2**g - 1) + 2*bn       # our G1 reversible double-read gate
        meas_total = lk + add + ulk
        print(f"    g={g:2d} (g_exp={ge},g_mul={gm}), n={bn:>4}:  "
              f"read 2^g-1={lk:<10}  add 2n={add:<6}  unlookup 2*sqrt={ulk:8.2f}")
        print(f"                             measured lookup-add total = {meas_total:12.2f}")
        print(f"                             reversible double-read (G1) = {rev_double:<12}  "
              f"(measured cheaper by {rev_double - meas_total:.1f} = one full read - sqrt fixup)")
    print()
    print("  RSA-2048 full tof_count (paper eh_rsa: n=2048, n_e=m+2l, m=ceil(n/2)-1, l=m-20):")
    results, (n, n_e, m, l) = rsa2048_total()
    print(f"    n={n}  m={m}  l={l}  n_e={n_e}   (0.3 n^3 = {0.3*n**3:.4e})")
    for key, (tof, ilc, ad, lk, ulk, pc) in results.items():
        ge,gm,rs,dp = key
        ratio = tof / 2.58e9
        print(f"    g_exp={ge} g_mul={gm} runway={rs} dev_pad={dp}: "
              f"tof={tof:.4e}  inner_loops={ilc:.3e}  (tof/2.58e9 = {ratio:.3f})")
    print()
    print("  NOTE: the exact 2.58e9 is the OPTIMIZED headline (paper searches windows &")
    print("        distances). Representative schedules bracket it within a small factor;")
    print("        the sqrt-cheap unlookup (2*sqrt(2^g)) is NEGLIGIBLE vs the 2^g read, so")
    print("        the leading term is (2n + 2^g) per window, matching main.tex:601.")


# ============================================================================
# PART 6: reconcile repo sqrt-count  vs  paper 2*sqrt(2^g)
# ============================================================================
def print_part6():
    print("PART 6 -- repo sqrt-count vs paper 2*sqrt(2^g)  (both O(2^(g/2)))")
    print("-"*72)
    print("  repo (PhaseupResource): toffoli_phaseup = 4*(2^w1 - 1) + 2*(2^w2 - 1)")
    print("       balanced w1=w2=g/2 : = 6*(2^(g/2) - 1)")
    print("  paper (main.tex:595)   : unlookup_depth = 2*sqrt(2^g) = 2*2^(g/2)")
    print()
    print(f"    {'g':>3} {'repo 6*(2^(g/2)-1)':>20} {'paper 2*2^(g/2)':>18} {'ratio repo/paper':>18}")
    for g in [2,4,6,8,10]:
        half = g/2
        repo  = 6*(2**(half) - 1)
        paper = 2*2**(half)
        print(f"    {g:>3} {repo:>20.3f} {paper:>18.3f} {repo/paper:>18.3f}")
    print()
    print("  RECONCILIATION: both are O(2^(g/2)) = O(sqrt(2^g)).")
    print("    repo/paper ratio -> 3.0 as g grows (6*2^(g/2) vs 2*2^(g/2)).")
    print("    The repo counts a CONCRETE select-swap phase-lookup skeleton (two one-hot")
    print("    reads 4*(2^w1-1) + lo-walk 2*(2^w2-1)); the paper quotes the asymptotic")
    print("    2*sqrt(2^g) leading constant. Constant factor 3, same sqrt scaling -- the")
    print("    repo is a valid (slightly looser-constant) realization of the paper's claim.")


# ============================================================================
if __name__ == "__main__":
    print("="*72)
    print("PAPER MEASURED LOOKUP-ADD-UNLOOKUP  --  COHERENT AMPLITUDE VALIDATION")
    print("  (Gidney-Ekera arXiv:1905.09749, main.tex:591-597; repo measWordUncompute)")
    print("="*72)
    print()
    print("PART 1-3 -- PAPER'S X-measure + phaseup unlookup = deterministic coherent add")
    print("-"*72)
    all_pass = True
    for g in [2, 3, 4]:
        for bits in [3, 4]:
            for seed in [0, 1, 2]:
                ok, me, de = run_coherent(g, bits, seed=seed, verbose=(seed==0))
                all_pass = all_pass and ok
                if seed != 0 and not ok:
                    print(f"    !! FAIL at g={g} bits={bits} seed={seed}: err={me:.2e} dens={de:.2e}")
    print(f"\n  ==> PART 1-3 OVERALL: {'ALL PASS' if all_pass else 'SOME FAIL'}")
    print()

    print("PART 4 -- WRONG Z-basis measure (mzList) collapses the address superposition")
    print("-"*72)
    all_collapse = True
    for g in [2, 3]:
        for bits in [3, 4]:
            coll, de, pur = run_zmeasure_contrast(g, bits, seed=0, verbose=True)
            all_collapse = all_collapse and coll
    print(f"\n  ==> PART 4 OVERALL: {'ALL COLLAPSE (mzList value-only, confirmed)' if all_collapse else 'CHECK'}")
    print()

    print_part5(); print()
    print_part6()
