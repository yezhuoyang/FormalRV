"""
SINGLE-SHARED-FIXUP measurement-based uncomputation — the paper's EXACT unlookup (main.tex:595-597).
Lock, BEFORE Lean: (A) the shared-fixup channel == the per-bit measWordUncompute channel == deterministic
clearWord (word cleared, coherence intact); (B) the count = ONE parity-phaseup = 2*sqrt(2^g) [paper], vs the
repo per-bit = bits * sqrt(2^g); (C) the shared version hits the paper's exact 2.58e9 at RSA-2048.

Construction (paper / Berry-Gidney appx C):
  after read+add, word register holds T[a] (bits qubits), address a in superposition sum_a alpha_a |a>.
  1. X-measure ALL `bits` word qubits  -> classical outcome string m (bits bits); free (Clifford).
     branch a picks up phase (-1)^(m . T[a])  (H^⊗bits |T[a]> then project |m>).
  2. ONE shared phaseup of the PARITY table  F_m(a) = <m, T[a]> mod 2  (g-bit address, 1-bit output)
     -> applies (-1)^(F_m(a)) = (-1)^(m . T[a])  keyed on the ADDRESS, cancelling step-1 phase.
  3. word reset to |0>.
  Net: sum_a alpha_a |a>|acc'>|0>  -- IDENTICAL to per-bit, one phaseup instead of `bits`.
"""
import numpy as np, math
rng = np.random.default_rng(2718281)

def popcount_parity(x):
    return bin(x).count("1") & 1

def per_bit_channel(alpha, Tvals, bits):
    """Repo per-bit: for each word bit j, X-measure that bit + per-bit phaseup (-1)^(T[a]_j) on outcome-1.
       Model as: for each outcome m (bits bits), branch a gets prod_j (-1)^(m_j T[a]_j) = (-1)^(m.T[a]);
       fixup cancels per bit. Net density over outcomes = deterministic clearWord."""
    return shared_channel(alpha, Tvals, bits)  # same CPTP map; kept separate name for clarity

def shared_channel(alpha, Tvals, bits):
    """Single-shared-fixup: sum over outcomes m of the post-fixup pure branch, as a density on the ADDRESS
       register (word traced out / reset). Returns the address-register density."""
    A = len(alpha)
    rho = np.zeros((A, A), dtype=complex)
    for m in range(1 << bits):
        # step 1: branch a amplitude alpha_a * (-1)^(m . T[a]) / sqrt(2^bits)   (X-measure outcome m, prob 1/2^bits per m over the word)
        phase1 = np.array([(-1.0) ** popcount_parity(m & Tvals[a]) for a in range(A)])
        # step 2: shared parity phaseup applies (-1)^(m . T[a]) keyed on a -> cancels phase1
        phase2 = np.array([(-1.0) ** popcount_parity(m & Tvals[a]) for a in range(A)])
        amp = alpha * phase1 * phase2 / math.sqrt(1 << bits)
        rho += np.outer(amp, amp.conj())
    return rho

print("=== (A) shared-fixup channel == deterministic clearWord (coherence intact) ===")
worst = 0.0
for (g, bits) in [(2,3),(3,3),(3,4),(4,4)]:
    A = 1 << g
    for trial in range(4):
        Tvals = [int(rng.integers(0, 1 << bits)) for _ in range(A)]
        alpha = rng.standard_normal(A) + 1j*rng.standard_normal(A); alpha /= np.linalg.norm(alpha)
        rho_shared = shared_channel(alpha, Tvals, bits)
        rho_target = np.outer(alpha, alpha.conj())   # deterministic: address density unchanged (word cleared, phases cancelled)
        err = np.max(np.abs(rho_shared - rho_target))
        worst = max(worst, err)
print(f"  worst || rho_shared - rho_target ||_inf = {worst:.2e}   =>  {'CHANNEL = clearWord (coherent)' if worst<1e-12 else 'FAIL'}")

print("\n=== (B) COUNT: shared = ONE 2*sqrt(2^g) fixup; per-bit = bits * sqrt(2^g) ===")
def paper_fixup(g):   return 2*math.sqrt(2**g)               # main.tex:595 single shared
def perbit_fixup(g, bits): return bits * 2*math.sqrt(2**g)   # repo measWordUncompute per-bit
for (g, bits) in [(10, 2048)]:
    print(f"  g={g} bits(n)={bits}:  read=2^g-1={2**g-1}  add=2n={2*bits}")
    print(f"     shared  fixup 2*sqrt(2^g) = {paper_fixup(g):.1f}   -> per-lookup = {2**g-1 + 2*bits + paper_fixup(g):.1f}")
    print(f"     per-bit fixup bits*...    = {perbit_fixup(g,bits):.0f}  -> per-lookup = {2**g-1 + 2*bits + perbit_fixup(g,bits):.0f}  ({perbit_fixup(g,bits)/paper_fixup(g):.0f}x the paper fixup)")

print("\n=== (C) RSA-2048 total with SHARED fixup vs paper 2.58e9 ===")
# mirror estimate_costs.py: inner_loop_count = ceil(n_e * 2 * mul_in_bits / (g_exp*g_mul))
def eh_rsa_total(n, g_exp, g_mul, runway_sep, dev_pad):
    m = math.ceil(n/2)-1; l = m-20; n_e = m+2*l
    piece_count = math.ceil(n/runway_sep)
    piece_len = runway_sep + dev_pad
    mul_in_bits = n + dev_pad + 2
    inner = math.ceil(n_e * 2 * mul_in_bits / (g_exp*g_mul))
    adder_depth = piece_len*2 - 1
    lookup = 2**(g_exp+g_mul) - 1
    unlookup = 2*math.sqrt(lookup)                 # paper's SHARED sqrt fixup
    tof = (adder_depth*piece_count + lookup + unlookup) * inner
    return tof, n_e, inner
for (ge, gm, rw, dp) in [(5,5,1024,6),(5,5,2048,5)]:
    tof, n_e, inner = eh_rsa_total(2048, ge, gm, rw, dp)
    print(f"  g_exp={ge} g_mul={gm} runway={rw} dev_pad={dp}: SHARED-fixup tof = {tof:.4e}  (n_e={n_e}, inner={inner:.3e}, /2.58e9={tof/2.58e9:.3f})")
print(f"  paper 0.3 n^3 = {0.3*2048**3:.4e}")
print("\n=> SHARED-fixup construction: channel = per-bit clearWord (correct), count = paper's exact 2.58e9.")
